-- Prove2me | solution 1 for OAI.SharpPlanar.IntegerIntervals.RBox.abs_bound_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-07T18:21:23.940261+00:00
-- url     : https://prove2.me/submissions/c1a3b441-341e-4969-bb64-382618802bda

import Mathlib
import Definitions.hex_13.hex_90.Def_OAIQ098G018
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Theorems.hex_84.hex_1f.Thm_OAI_SharpPlanar_IntegerIntervals_precision_pos_g

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Intervals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Integer interval arithmetic for a planar Fourier certificate

Real and complex interval operations with precision `10^30`, including checked
Taylor bounds for the complex exponential and rational Fourier kernels.
-/

namespace SharpPlanar
namespace IntegerIntervals

lemma RBox.abs_bound_g_oai {a : RBox} {x : ℝ} (hx : a.Contains x) :
    (precision:ℝ)*|x| ≤ (a.bound:ℝ) := by
  rw [← abs_of_pos precision_pos_g,← abs_mul,abs_le]
  have h₁ : -(a.bound:ℝ) ≤ (a.lo:ℝ) := by
    have hh := (neg_abs_le a.lo).trans (le_refl a.lo)
    have hu : |a.lo| ≤ a.bound := le_max_left _ _
    exact_mod_cast (neg_le_neg hu).trans hh
  have h₂ : (a.hi:ℝ) ≤ (a.bound:ℝ) := by
    exact_mod_cast (le_abs_self a.hi).trans (le_max_right |a.lo| |a.hi|)
  exact ⟨h₁.trans hx.1,hx.2.trans h₂⟩

end IntegerIntervals
end SharpPlanar

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.IntegerIntervals.RBox.abs_bound_g_oai := @OAI.SharpPlanar.IntegerIntervals.RBox.abs_bound_g_oai
