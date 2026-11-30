-- Prove2me | solution 1 for PolyaBridge.CoerciveForm.formInverse_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:09:38.325138+00:00
-- url     : https://prove2.me/submissions/3ac2d8f1-491c-40d3-bfd0-65ea748663b1

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_4c.hex_54.Thm_PolyaBridge_CoerciveForm_solution_form
public import Theorems.hex_05.hex_c9.Thm_PolyaBridge_CoerciveForm_formInverse_inner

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
    (hB : IsCoercive B) (hBsym : ∀ u v, B u v = B v u) :
    (formInverse J B hB).IsSymmetric := by
  intro f g
  calc
    ⟪formInverse J B hB f, g⟫_ℝ =
        B (PolyaBridge.CoerciveForm.solution J B hB g) (PolyaBridge.CoerciveForm.solution J B hB f) := formInverse_inner J B hB f g
    _ = B (PolyaBridge.CoerciveForm.solution J B hB f) (PolyaBridge.CoerciveForm.solution J B hB g) := hBsym _ _
    _ = ⟪f, formInverse J B hB g⟫_ℝ := solution_form J B hB f _
end PolyaBridge.CoerciveForm
