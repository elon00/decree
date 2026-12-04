import LeanVerify.Invariants
namespace LeanVerify
theorem decree_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : decreeMint st amt val = none := by
  simp [decreeMint, hLock]

theorem decree_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * decreeUnitCostWei) : decreeMint st amt val = none := by
  unfold decreeMint
  simp [Nat.not_le_of_lt hUnder]

theorem decree_zero_owner_rejected (st : ContractState) :
    decreeAcceptOwner st 0 = none := by
  simp [decreeAcceptOwner]
end LeanVerify
