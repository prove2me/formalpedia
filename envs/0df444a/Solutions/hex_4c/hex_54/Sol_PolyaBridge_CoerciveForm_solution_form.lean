-- Prove2me | solution 1 for PolyaBridge.CoerciveForm.solution_form
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:03:50.363147+00:00
-- url     : https://prove2.me/submissions/b3755462-0ddc-4e9a-b1b6-a5888370c771

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_e1.hex_24.Thm_PolyaBridge_CoerciveForm_riesz_solution

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
open PolyaBridge PolyaBridge.CoerciveForm
open scoped InnerProductSpace
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
namespace PolyaBridge.CoerciveForm
theorem _root_.solution (J : V →L[ℝ] H) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : IsCoercive B) (f : H) (v : V) :
    B (solution J B hB f) v = ⟪f, J v⟫_ℝ := by
  rw [← hB.continuousLinearEquivOfBilin_apply, riesz_solution]
  exact ContinuousLinearMap.adjoint_inner_left J v f
end PolyaBridge.CoerciveForm
