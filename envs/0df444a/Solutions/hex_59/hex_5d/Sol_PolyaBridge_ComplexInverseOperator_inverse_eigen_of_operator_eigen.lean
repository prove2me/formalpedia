-- Prove2me | solution 1 for PolyaBridge.ComplexInverseOperator.inverse_eigen_of_operator_eigen
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:46:01.394259+00:00
-- url     : https://prove2.me/submissions/211ab632-6461-49f5-adbd-e71084ae7c4c

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_f8.hex_c8.Thm_PolyaBridge_InverseOperator_inverse_apply
public import Theorems.hex_56.hex_7d.Thm_PolyaBridge_ComplexInverseOperator_domainVector_coe
public import Theorems.hex_3a.hex_3f.Thm_PolyaBridge_ComplexInverseOperator_apply_vector
public import Theorems.hex_97.hex_f3.Thm_PolyaBridge_ComplexInverseOperator_inverse_apply
attribute [local simp] PolyaBridge.ComplexInverseOperator.domainVector_coe
attribute [local simp] PolyaBridge.ComplexInverseOperator.apply_vector

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.ComplexInverseOperator
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
omit [CompleteSpace H]
namespace PolyaBridge.ComplexInverseOperator
theorem _root_.solution (K : H →L[ℂ] H)
    (hKinj : Function.Injective K) (lam : ℂ) (hlam : lam ≠ 0)
    (u : (operator K).domain) (hu : operator K u = lam • (u : H)) :
    K (u : H) = lam⁻¹ • (u : H) := by
  have h := inverse_apply K hKinj u
  rw [hu, map_smul] at h
  have h' := congrArg (fun x : H => lam⁻¹ • x) h
  simpa only [smul_smul, inv_mul_cancel₀ hlam, one_smul] using h'
end PolyaBridge.ComplexInverseOperator
