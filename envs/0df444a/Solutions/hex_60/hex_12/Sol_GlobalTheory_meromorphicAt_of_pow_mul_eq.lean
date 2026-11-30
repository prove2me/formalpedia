-- Prove2me | solution 1 for GlobalTheory.meromorphicAt_of_pow_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:25:34.464877+00:00
-- url     : https://prove2.me/submissions/8bc8574b-46fa-4263-9f01-55bcdc7c1309

import Mathlib
import Definitions.hex_ba.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyEqNhdsNEOfMeromorphicOfEqOnHalfPlane

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {f H : ℂ → ℂ} {s₁ : ℂ} {k : ℕ} {r : ℝ} (hr : 0 < r)
    (h : ∀ s ∈ Metric.ball s₁ r, s ≠ s₁ → H s = (s - s₁) ^ k * f s)
    (hH : DifferentiableOn ℂ H (Metric.ball s₁ r)) : MeromorphicAt f s₁ := by
  have hb : Metric.ball s₁ r ∈ 𝓝 s₁ := Metric.ball_mem_nhds _ hr
  have ha : AnalyticAt ℂ H s₁ := hH.analyticAt hb
  refine ⟨k + 1, ?_⟩
  have h1 : AnalyticAt ℂ (fun z => (z - s₁) * H z) s₁ :=
    (analyticAt_id.sub analyticAt_const).mul ha
  refine h1.congr ?_
  filter_upwards [hb] with z hz
  by_cases hzs : z = s₁
  · simp [hzs]
  · rw [h z hz hzs, smul_eq_mul]; ring
end GlobalTheory
