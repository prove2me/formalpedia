-- Prove2me | solution 1 for PolyaBridge.InverseOperator.formalAdjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:58:27.724341+00:00
-- url     : https://prove2.me/submissions/3ebc9439-5d42-45ad-91bb-735da30403fe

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
theorem _root_.solution (K : H →L[ℝ] H) (hKinj : Function.Injective K)
    (hKsym : K.IsSymmetric) : (operator K).IsFormalAdjoint (operator K) := by
  intro u v
  calc
    ⟪operator K u, (v : H)⟫_ℝ = ⟪operator K u, K (operator K v)⟫_ℝ := by
      rw [inverse_apply K hKinj]
    _ = ⟪K (operator K u), operator K v⟫_ℝ := (hKsym _ _).symm
    _ = ⟪(u : H), operator K v⟫_ℝ := by rw [inverse_apply K hKinj]
end PolyaBridge.InverseOperator
