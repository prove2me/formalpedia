-- Prove2me | solution 1 for PolyaBridge.InverseOperator.inverse_eigen_of_operator_eigen
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:07:36.917014+00:00
-- url     : https://prove2.me/submissions/7a916846-a888-435c-9f34-63338807bfc2

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_f8.hex_c8.Thm_PolyaBridge_InverseOperator_inverse_apply

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
open PolyaBridge PolyaBridge.InverseOperator
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]
omit [CompleteSpace H]
namespace PolyaBridge.InverseOperator
theorem _root_.solution (K : H →L[ℝ] H)
    (hKinj : Function.Injective K) (lam : ℝ) (hlam : lam ≠ 0)
    (u : (operator K).domain) (hu : operator K u = lam • (u : H)) :
    K (u : H) = lam⁻¹ • (u : H) := by
  have h := inverse_apply K hKinj u
  rw [hu, map_smul] at h
  have h' := congrArg (fun x : H => lam⁻¹ • x) h
  simpa only [smul_smul, inv_mul_cancel₀ hlam, one_smul] using h'
end PolyaBridge.InverseOperator
