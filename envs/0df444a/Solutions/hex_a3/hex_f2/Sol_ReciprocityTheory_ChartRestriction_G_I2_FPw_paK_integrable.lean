-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.FPw.paK_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T17:10:21.819479+00:00
-- url     : https://prove2.me/submissions/61d12651-b5ad-4d2a-b16f-49981f7fcf70

import Definitions.hex_f5.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FourierProjections_HfEqInner
import Definitions.hex_a5.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FourierProjections_PaUContinuous
import Theorems.hex_78.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_I2_pa_integrable_of_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.I2.FPw
open MeasureTheory Complex
noncomputable section
variable {ι : Type} [Fintype ι]
open Classical
namespace ReciprocityTheory.ChartRestriction.G.I2.FPw
theorem _root_.solution {q : ℕ} (hq : 1 ≤ q) (c : ℕ) : Integrable (paK (ι := ι) q c) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine pa_integrable_of_le (f := paK q c) ?_ (2 * c) (b := q * Real.pi) (C := 1) (by positivity)
    zero_le_one fun u => ?_
  · unfold paK
    fun_prop
  · rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (by unfold paK; positivity)]
    rfl
end ReciprocityTheory.ChartRestriction.G.I2.FPw
