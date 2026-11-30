-- Prove2me | solution 1 for GlobalTheory.meromorphicAt_of_localForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:25:30.790249+00:00
-- url     : https://prove2.me/submissions/4bec7788-84a9-4e6b-b883-8abb5b3483e6

import Mathlib
import Definitions.hex_47.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeromorphicIdentityContinuation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {f : ℂ → ℂ} {s₀ : ℂ}
    (h : ∃ (k : ℕ) (U : Set ℂ) (Hol : ℂ → ℂ), U ∈ 𝓝 s₀ ∧ (∀ s ∈ U, s ≠ s₀ → Hol s = (s - s₀) ^ k * f s) ∧
      DifferentiableOn ℂ Hol U) : MeromorphicAt f s₀ := by
  obtain ⟨k, U, Hol, hU, hEq, hD⟩ := h
  have hA : AnalyticAt ℂ Hol s₀ := hD.analyticAt hU
  have hM : MeromorphicAt (fun s => (s - s₀) ^ (-(k : ℤ)) • Hol s) s₀ :=
    ((analyticAt_id.sub analyticAt_const).meromorphicAt.zpow (-(k : ℤ))).smul hA.meromorphicAt
  refine hM.congr ?_
  have hU' : U ∈ 𝓝[≠] s₀ := nhdsWithin_le_nhds hU
  have : ∀ᶠ s in 𝓝[≠] s₀, s ∈ U ∧ s ≠ s₀ :=
    Filter.Eventually.and hU' self_mem_nhdsWithin
  filter_upwards [this] with s ⟨hsU, hne⟩
  have hne' : (s - s₀) ≠ 0 := sub_ne_zero.mpr hne
  simp only [smul_eq_mul, hEq s hsU hne, zpow_neg, zpow_natCast]
  field_simp
end GlobalTheory
