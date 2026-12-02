-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.re_S
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T11:57:59.639611+00:00
-- url     : https://prove2.me/submissions/c180cfeb-6892-46fc-8f44-5868f6f350bc

import Definitions.hex_8d.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UQEqZero
import Definitions.hex_cc.hex_04.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAC
import Definitions.hex_f6.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_DifferentiableZeroModeLiftOf
import Theorems.hex_31.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_norm_uc_sq
import Theorems.hex_30.hex_04.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_norm_sq_decomp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution {ι : Type} [Fintype ι] {K : Submodule ℝ (EuclideanSpace ℂ ι)}
    (hK : ∀ a ∈ K, ∀ b ∈ K, (Hf a b).im = 0) (w : EuclideanSpace ℂ ι) :
    (S K w).re = ‖w‖ ^ 2 - ‖p2 K w‖ ^ 2 - 2 * ‖uc K w‖ ^ 2 := by
  rw [norm_sq_decomp hK, norm_uc_sq, S, Complex.re_sum]
  have hz : ∀ k, ‖z K k w‖ ^ 2 = (z K k w).re ^ 2 + (z K k w).im ^ 2 := fun k => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [hz, sq, Complex.mul_re]
  rw [Finset.mul_sum]
  have h3 : ∑ k, ((z K k w).re * (z K k w).re - (z K k w).im * (z K k w).im) =
      ∑ k, ((z K k w).re * (z K k w).re + (z K k w).im * (z K k w).im) -
        ∑ k, 2 * ((z K k w).im * (z K k w).im) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [h3]; ring
end ReciprocityTheory.ChartRestriction.G.I2.Col
