-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeMultiplicative_ratio_step_cba20afaac69
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:12:39.404611+00:00
-- url     : https://prove2.me/submissions/a4b5508c-a906-45b7-ac78-163c9787b524

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_c2.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingWeight
import Definitions.hex_25.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwistIntersectionInt
import Definitions.hex_4a.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsUnitApprox
import Definitions.hex_80.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantsRegular
import Definitions.hex_6a.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsFormOfMemChartRingZ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ArithmeticVolumeMultiplicative
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ArithmeticVolumeMultiplicative
theorem _root_.solution {a1 a2 hn nv nw ℓ E r N : ℝ} {n : ℕ} (ha2 : 0 < a2) (hhn : 0 < hn) (hnw : 0 ≤ nw)
    (hℓ : 0 < ℓ) (hN : 0 < N) (hvw : nw * nv = 1)
    (h1 : a1 * (N * nv * hn) / (N ^ 2 * a2 * hn * ℓ ^ n) ≤ E * r) :
    a1 / (a2 * ℓ ^ n) ≤ N * nw * (E * r) := by
  have hℓn : 0 < ℓ ^ n := pow_pos hℓ n
  have e : a1 * (N * nv * hn) / (N ^ 2 * a2 * hn * ℓ ^ n) = a1 / (a2 * ℓ ^ n) * nv / N := by
    field_simp
  rw [e] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ N * nw)
  have e2 : N * nw * (a1 / (a2 * ℓ ^ n) * nv / N) = a1 / (a2 * ℓ ^ n) * (nw * nv) := by
    field_simp
  rw [e2, hvw, mul_one] at h2
  exact h2
end GroundTheory.Heights₂.Heights.HilbertSamuel.ArithmeticVolumeMultiplicative
