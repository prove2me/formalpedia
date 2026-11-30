-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_geom_succ_inv_502c81c45cdf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T18:55:01.397225+00:00
-- url     : https://prove2.me/submissions/1ad91438-ac2d-4b32-96a9-5bdaead39dfc

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_ae.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PKaPBound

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
theorem _root_.solution (p : ℕ) (hp : 2 ≤ p) :
    HasSum (fun n : ℕ => ((p : ℝ) ^ (n + 1))⁻¹) (1 / ((p : ℝ) - 1)) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hq0 : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
  have hq1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (p : ℝ)⁻¹
  have hfun : (fun n : ℕ => (p : ℝ)⁻¹ * (p : ℝ)⁻¹ ^ n) = fun n : ℕ => ((p : ℝ) ^ (n + 1))⁻¹ := by
    funext n
    rw [← inv_pow, pow_succ, mul_comm]
  rw [hfun] at h
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hsub : (1 : ℝ) - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / p := by field_simp
  have hv : (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹ = 1 / ((p : ℝ) - 1) := by
    rw [hsub, inv_div, ← mul_div_assoc, inv_mul_cancel₀ hp0]
  rw [hv] at h
  exact h
end GroundTheory.Heights₂.Heights.TheoremB
