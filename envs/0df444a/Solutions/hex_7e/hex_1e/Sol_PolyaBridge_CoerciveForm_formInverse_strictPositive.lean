-- Prove2me | solution 1 for PolyaBridge.CoerciveForm.formInverse_strictPositive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:31:04.677976+00:00
-- url     : https://prove2.me/submissions/a7cffdd3-55f3-4b44-9302-1fd8e3b5cfd8

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_05.hex_c9.Thm_PolyaBridge_CoerciveForm_formInverse_inner
public import Theorems.hex_09.hex_03.Thm_PolyaBridge_CoerciveForm_form_self_pos
public import Theorems.hex_36.hex_94.Thm_PolyaBridge_CoerciveForm_solution_eq_zero_iff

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
theorem _root_.solution (J : V →L[ℝ] H) (hJdense : DenseRange J)
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B)
    (f : H) (hf : f ≠ 0) : 0 < ⟪formInverse J B hB f, f⟫_ℝ := by
  rw [formInverse_inner]
  apply form_self_pos B hB
  intro h
  exact hf ((solution_eq_zero_iff J hJdense B hB f).mp h)
end PolyaBridge.CoerciveForm
