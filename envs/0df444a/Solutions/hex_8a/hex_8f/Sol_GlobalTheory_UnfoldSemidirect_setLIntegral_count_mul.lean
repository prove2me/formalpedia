-- Prove2me | solution 1 for GlobalTheory.UnfoldSemidirect.setLIntegral_count_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:29:02.726879+00:00
-- url     : https://prove2.me/submissions/de680227-4058-4078-8113-2e8c6c51da16

import Mathlib
import Definitions.hex_7b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIndicatorTsumOneStatement
import Definitions.hex_76.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainUnfoldSubgroupStatement
import Definitions.hex_85.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingIntegralCountable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.UnfoldSemidirect
namespace GlobalTheory.UnfoldSemidirect
theorem _root_.solution {G : Type} [Group G] [MeasurableSpace G] (N Q : Subgroup G)
    (μN : Measure N) (𝓕 : Set N) (D B : Set G) (h : G) (a : ENNReal)
    (hh : Measurable (fun n : N => n.1 * h)) (hB : MeasurableSet B)
    (hχ : ∀ y ∉ B, ∑' q : Q, D.indicator (1 : G → ENNReal) (q.1 * y) = 1)
    (h0 : (∫⁻ n, B.indicator (1 : G → ENNReal) (n.1 * h) ∂μN) * a = 0) :
    (∫⁻ n in 𝓕, ∑' q : Q, D.indicator (1 : G → ENNReal) (q.1 * (n.1 * h)) ∂μN) * a = μN 𝓕 * a := by
  classical
  rcases mul_eq_zero.1 h0 with h1 | h1
  · have hfun : (fun n : N => B.indicator (1 : G → ENNReal) (n.1 * h))
        = ((fun n : N => n.1 * h) ⁻¹' B).indicator 1 := by
      funext n; simp [Set.indicator_apply]
    have hpre : μN ((fun n : N => n.1 * h) ⁻¹' B) = 0 := by
      rw [← lintegral_indicator_one (hh hB), ← hfun]; exact h1
    have hae : ∀ᵐ n ∂μN, ∑' q : Q, D.indicator (1 : G → ENNReal) (q.1 * (n.1 * h)) = 1 := by
      rw [ae_iff]
      refine measure_mono_null ?_ hpre
      intro n hn
      by_contra hnB
      exact hn (hχ _ hnB)
    rw [lintegral_congr_ae (ae_restrict_of_ae hae)]
    simp
  · simp [h1]
end GlobalTheory.UnfoldSemidirect
