-- Prove2me | solution 1 for PolyaBridge.ComplexInverseOperator.formalAdjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:46:22.414731+00:00
-- url     : https://prove2.me/submissions/92a2c3b2-bd56-48bd-ade5-f852f7af6017

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_f8.hex_c8.Thm_PolyaBridge_InverseOperator_inverse_apply
public import Theorems.hex_97.hex_f3.Thm_PolyaBridge_ComplexInverseOperator_inverse_apply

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
theorem _root_.solution (K : H →L[ℂ] H) (hKinj : Function.Injective K)
    (hKsym : K.IsSymmetric) : (operator K).IsFormalAdjoint (operator K) := by
  intro u v
  calc
    ⟪operator K u, (v : H)⟫_ℂ = ⟪operator K u, K (operator K v)⟫_ℂ := by
      rw [inverse_apply K hKinj]
    _ = ⟪K (operator K u), operator K v⟫_ℂ := (hKsym _ _).symm
    _ = ⟪(u : H), operator K v⟫_ℂ := by rw [inverse_apply K hKinj]
end PolyaBridge.ComplexInverseOperator
