-- Prove2me | solution 1 for GlobalTheory.PolarCompare.exp_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:56:15.300579+00:00
-- url     : https://prove2.me/submissions/d8a90501-f505-40d9-923e-99a4e3050143

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_d7.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadricPointGaugePolarCoordinatesCompareTangentG
import Theorems.hex_ad.hex_7a.Thm_GlobalTheory_PolarCompare_norm_exp_eq
import Theorems.hex_d0.hex_3f.Thm_GlobalTheory_PolarCompare_abs_sin_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding GlobalTheory.CompactDualQuot
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.PolarCompare
namespace GlobalTheory.PolarCompare
theorem _root_.solution (θ : ℝ) (h : |θ| ≤ Real.pi) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| ∧
    |θ| ≤ 2 * ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ∧
    (|θ| ≤ 2 → |θ| - |θ| ^ 3 / 16 ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖) := by
  have hp := Real.pi_pos
  have h0 := abs_nonneg θ
  have e1 : |θ / 2| = |θ| / 2 := by rw [abs_div]; norm_num
  rw [norm_exp_eq, abs_sin_eq _ (by rw [e1]; linarith), e1]
  set T := |θ|
  refine ⟨?_, ?_, fun h2 => ?_⟩
  · have := Real.sin_le (x := T / 2) (by linarith)
    linarith
  · have h1 := Real.mul_le_sin (x := T / 2) (by linarith) (by linarith)
    have h2 : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) hp]
      have := Real.pi_le_four
      linarith
    nlinarith
  · rcases h0.eq_or_lt with h3 | h3
    · rw [← h3]; simp
    · have := Real.sin_gt_sub_cube (x := T / 2) (by linarith)
      nlinarith [pow_nonneg h0 3]
end GlobalTheory.PolarCompare
