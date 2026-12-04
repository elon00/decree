import LeanVerify.Correctness
namespace LeanVerify
def decreeInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (decreeMint decreeInit 2 (2 * decreeUnitCostWei)).isSome = true := by decide
example : decreeMint { decreeInit with locked := 2 } 1 decreeUnitCostWei = none := by decide
example : decreeAcceptOwner decreeInit 0 = none := by decide
end LeanVerify
