import LeanVerify.Transitions
namespace LeanVerify
def decreeSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= decreeMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
