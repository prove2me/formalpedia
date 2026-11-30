-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.HilbertPairing.pair_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:33:29.479534+00:00
-- url     : https://prove2.me/submissions/5f0a3f4e-d364-40b8-92b6-997670e16d5b

import Mathlib
import Definitions.hex_30.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AEConst
import Definitions.hex_97.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_ClosureBound
import Theorems.hex_c7.hex_cb.Thm_PositivityTheory_KB_SpectralGap_HilbertPairing_norm_split
import Theorems.hex_c3.hex_53.Thm_PositivityTheory_KB_SpectralGap_HilbertPairing_inner_x_P

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.HilbertPairing
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace PositivityTheory.KB.SpectralGap.HilbertPairing
theorem _root_.solution (Wa Wb K : Submodule ℝ H) [Wa.HasOrthogonalProjection] [Wb.HasOrthogonalProjection]
    (hK : K ≤ Wa) (hang : ∀ u ∈ Wa, u ∈ Kᗮ → ∀ u' ∈ Wb, |⟪u, u'⟫_ℝ| ≤ 1 / 5 * (‖u‖ * ‖u'‖))
    (x : H) (hx : x ∈ Kᗮ) : 4 / 5 * ‖x‖ ^ 2 ≤ ‖q Wa x‖ ^ 2 + ‖q Wb x‖ ^ 2 := by
  set a := Wa.starProjection x with ha_def
  set b := Wb.starProjection x with hb_def
  have ha : a ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro k hk
    rw [real_inner_comm, ha_def, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (hK hk)]
    exact (Submodule.mem_orthogonal' _ _).1 hx k hk
  have hab := hang a (Wa.starProjection_apply_mem x) ha b (Wb.starProjection_apply_mem x)
  have hxa := inner_x_P Wa x
  have hxb := inner_x_P Wb x
  have na := norm_split Wa x
  have nb := norm_split Wb x
  rw [← ha_def] at hxa na
  rw [← hb_def] at hxb nb
  have hcs : ⟪x, a + b⟫_ℝ ≤ ‖x‖ * ‖a + b‖ := real_inner_le_norm _ _
  have hn : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := norm_add_sq_real a b
  rw [inner_add_right, hxa, hxb] at hcs
  set s := ‖a‖ ^ 2 + ‖b‖ ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  have h1 : 2 * ⟪a, b⟫_ℝ ≤ 1 / 5 * s := by
    have := le_abs_self ⟪a, b⟫_ℝ
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have h2 : s * s ≤ ‖x‖ ^ 2 * (6 / 5 * s) := by
    have e1 : s * s ≤ (‖x‖ * ‖a + b‖) * (‖x‖ * ‖a + b‖) := mul_self_le_mul_self hs0 hcs
    have e2 : ‖a + b‖ ^ 2 ≤ 6 / 5 * s := by rw [hn]; linarith
    calc s * s ≤ (‖x‖ * ‖a + b‖) * (‖x‖ * ‖a + b‖) := e1
      _ = ‖x‖ ^ 2 * ‖a + b‖ ^ 2 := by ring
      _ ≤ ‖x‖ ^ 2 * (6 / 5 * s) := mul_le_mul_of_nonneg_left e2 (by positivity)
  have h3 : s ≤ 6 / 5 * ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
  linarith
end PositivityTheory.KB.SpectralGap.HilbertPairing
