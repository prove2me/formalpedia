-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FubiniLevi_lagrange_sum_6d7fcf34a577
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:06:08.246812+00:00
-- url     : https://prove2.me/submissions/2925c79a-3985-4d8d-a40d-eedb1ff2d511

import Mathlib
import Definitions.hex_aa.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_FubiniLevi
import Definitions.hex_dc.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_FubiniLeviGen
import Theorems.hex_fc.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FubiniLevi_reInner_apply_5e2c6f879ab5


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.LowerBoundFree.FubiniLevi
open ReciprocityTheory.ChartRestriction.G.Geo
variable {J : Type} [Fintype J]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FubiniLevi
theorem _root_.solution (z w : J → ℂ) :
    ∑ p, ∑ q, Complex.normSq (z p * w q - z q * w p) =
      2 * (sqSum z * sqSum w - (reInner z w ^ 2 + reInner z (Complex.I • w) ^ 2)) := by
  set r : J → ℝ := fun p => (z p).re * (w p).re + (z p).im * (w p).im with hr
  set s : J → ℝ := fun p => (z p).im * (w p).re - (z p).re * (w p).im with hs
  set G : J → J → ℝ := fun p q => ‖z p‖ ^ 2 * ‖w q‖ ^ 2 - r p * r q - s p * s q with hG
  have hrw : reInner z w = ∑ p, r p := by rw [reInner_apply]
  have hsw : reInner z (Complex.I • w) = ∑ p, s p := by
    rw [reInner_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, hs]
    ring
  have key : ∀ p q, Complex.normSq (z p * w q - z q * w p) = G p q + G q p := by
    intro p q
    simp only [hG, hr, hs, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im]
    ring
  have hsym : ∑ p, ∑ q, G q p = ∑ p, ∑ q, G p q := Finset.sum_comm
  have hexp : sqSum z * sqSum w - (reInner z w ^ 2 + reInner z (Complex.I • w) ^ 2) = ∑ p, ∑ q, G p q := by
    rw [hrw, hsw, sqSum, sqSum, sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [hG]
    ring
  simp_rw [key, Finset.sum_add_distrib]
  rw [hsym, hexp]
  ring
end GroundTheory.Heights₂.Heights.LowerBoundFree.FubiniLevi
