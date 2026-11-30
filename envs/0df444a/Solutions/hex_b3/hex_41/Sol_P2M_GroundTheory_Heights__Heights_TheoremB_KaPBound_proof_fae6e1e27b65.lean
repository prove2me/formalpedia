-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_KaPBound_proof_fae6e1e27b65
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:51.660855+00:00
-- url     : https://prove2.me/submissions/79878d4b-f41d-42c8-85bd-b923c47f5c0e

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_ae.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PKaPBound
import Theorems.hex_69.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_rankLie_bounds_1ab262b01510
import Theorems.hex_95.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_geom_succ_inv_502c81c45cdf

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
namespace GroundTheory.Heights₂.Heights.TheoremB
namespace KaPBound
theorem _root_.solution : KaPBound.Statement := by
  intro d p φ hp _ τ
  have hp2 := hp.two_le
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hg := geom_succ_inv p hp2
  set a : ℕ → ℝ := fun n => ((p : ℝ) ^ (n + 1))⁻¹ with ha
  set r : ℕ → ℝ := fun n => (rankLie d ((φ ^ (n + 1)) (τ, false)) : ℝ) with hr
  have ha0 : ∀ n, 0 < a n := fun n => inv_pos.mpr (pow_pos (by linarith) _)
  have hterm0 : ∀ n, 0 ≤ a n * r n := fun n =>
    mul_nonneg (ha0 n).le (by linarith [(rankLie_bounds d ((φ ^ (n + 1)) (τ, false))).1])
  have htermle : ∀ n, a n * r n ≤ (d.N : ℝ) * a n := fun n => by
    rw [mul_comm (d.N : ℝ)]
    exact mul_le_mul_of_nonneg_left (rankLie_bounds d ((φ ^ (n + 1)) (τ, false))).2 (ha0 n).le
  have hNs : HasSum (fun n => (d.N : ℝ) * a n) ((d.N : ℝ) * (1 / ((p : ℝ) - 1))) := hg.mul_left _
  have hsum : Summable (fun n => a n * r n) :=
    Summable.of_nonneg_of_le hterm0 htermle hNs.summable
  have hk : kaP d p φ τ = ∑' n, a n * r n := rfl
  rw [hk]
  constructor
  · have h0 : 0 < a 0 * r 0 :=
      mul_pos (ha0 0) (by linarith [(rankLie_bounds d ((φ ^ (0 + 1)) (τ, false))).1])
    exact hsum.tsum_pos hterm0 0 h0
  · calc ∑' n, a n * r n ≤ ∑' n, (d.N : ℝ) * a n := hsum.tsum_le_tsum htermle hNs.summable
      _ = (d.N : ℝ) * (1 / ((p : ℝ) - 1)) := hNs.tsum_eq
      _ = (d.N : ℝ) / ((p : ℝ) - 1) := by ring
end KaPBound
end GroundTheory.Heights₂.Heights.TheoremB
