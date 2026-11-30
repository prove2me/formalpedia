-- Prove2me | solution 1 for PolyaBridge.CoerciveForm.formInverse_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:32:17.187142+00:00
-- url     : https://prove2.me/submissions/e593cd8e-9cb2-4395-b724-b16e402647a9

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_7e.hex_1e.Thm_PolyaBridge_CoerciveForm_formInverse_strictPositive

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
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B) :
    Function.Injective (formInverse J B hB) := by
  change Function.Injective (formInverse J B hB).toLinearMap
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  change formInverse J B hB f = 0 at hf
  by_contra h
  have hp := formInverse_strictPositive J hJdense B hB f h
  rw [hf, inner_zero_left] at hp
  exact (lt_irrefl 0) hp
end PolyaBridge.CoerciveForm
