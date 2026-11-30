-- Prove2me | solution 1 for ChatterjeeSamuelson.UniformEquilibrium.Supplement.offer_strategies_monotone
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:13:36.754103+00:00
-- url     : https://prove2.me/submissions/c8131399-97bb-405c-abe2-7dede9b08989

import Mathlib
import Definitions.hex_ab.hex_7b.Def_ChatterjeeSamuelson_Shared_buyerProfit
import Definitions.hex_70.hex_57.Def_ChatterjeeSamuelson_Shared_sellerProfit
import Definitions.hex_a5.hex_90.Def_ChatterjeeSamuelson_Shared_IsEquilibrium

open MeasureTheory ProbabilityTheory Set

open ChatterjeeSamuelson

/-- Theorem 1 (corrected) (Chatterjee & Samuelson, *Bargaining under Incomplete
Information*, Oper. Res. 31(5) 1983, §2, Theorem 1, p. 839 [PDF 5]; proof pp. 839–840
[PDF 5–6]): "Under the sealed offer bargaining rule, the equilibrium bargaining strategies of
the buyer and seller are increasing in the respective reservation prices."

Let `(S, B)` be an equilibrium (`Shared.IsEquilibrium`) of the sealed-offer game with split
`k ∈ [0, 1]`, buyer belief `μb` about the seller's value and seller belief `μs` about the
buyer's value, values ranging over `[loS, hiS]` (seller) and `[loB, hiB]` (buyer). Write
`G(b) = μb {x | S x ≤ b}` (probability that the buyer's offer `b` trades) and
`H(s) = μs {x | s ≤ B x}` (probability that the seller's ask `s` trades). Then

1. (buyer) if `0 < k`, for buyer values `v < v'` in `[loB, hiB]` such that one of the two
   offers `B v`, `B v'` trades with positive probability, `B v ≤ B v'`;
2. (seller) if `k < 1`, for seller values `v < v'` in `[loS, hiS]` such that one of the two
   asks `S v`, `S v'` trades with positive probability, `S v ≤ S v'`.

*Formalization Note.* "Increasing" is weak monotonicity: the proof concludes `b' ≥ b`, and
the paper's constant equilibrium (p. 849) is not strictly increasing. The printed theorem is
false without the two premises added here (see the mission's DISPROOF record): a type whose
offer trades with probability zero may offer anything that never trades (Example 1(a) allows
a decreasing `B` below `((1 − k)/2) v̄`), and at `k = 0` (buyer) or `k = 1` (seller) the
price does not depend on one's own offer, so offers inside a gap of the opponent's offers are
payoff-equivalent and an equilibrium with uniform beliefs and a non-monotone `B` exists. The
premises are exactly those the paper's proof uses: the step "lower his offer to b′ and
increase his profit" gains `k (b − b') G(b)`, positive only when `k > 0` and `G(b) > 0`; §2
restricts to equilibria in which trade occurs with positive probability.
Beliefs are arbitrary probability measures (the paper's strictly increasing differentiable
distribution functions are a special case; the proof "requires no special assumptions").
`Measurable S`, `Measurable B`, `Integrable S μb`, `Integrable B μs` are added because the
expected profits are Bochner integrals, which are `0` for non-integrable integrands; the
paper's offer distributions have bounded supports. -/
theorem solution (k : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (μb μs : Measure ℝ) [IsProbabilityMeasure μb] [IsProbabilityMeasure μs]
    (loS hiS loB hiB : ℝ) (S B : ℝ → ℝ)
    (hSmeas : Measurable S) (hBmeas : Measurable B)
    (hSint : Integrable S μb) (hBint : Integrable B μs)
    (heq : Shared.IsEquilibrium k μb μs loS hiS loB hiB S B) :
    (∀ v ∈ Icc loB hiB, ∀ v' ∈ Icc loB hiB, v < v' → 0 < k →
        (0 < μb {x | S x ≤ B v} ∨ 0 < μb {x | S x ≤ B v'}) → B v ≤ B v') ∧
      (∀ v ∈ Icc loS hiS, ∀ v' ∈ Icc loS hiS, v < v' → k < 1 →
        (0 < μs {x | S v ≤ B x} ∨ 0 < μs {x | S v' ≤ B x}) → S v ≤ S v') := by
          have key : ∀ (k : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (T : ℝ → ℝ),
              Measurable T → Integrable T μ → 0 < k → ∀ v v' b b' : ℝ, v < v' →
              Shared.buyerProfit k μ T b' v ≤ Shared.buyerProfit k μ T b v →
              Shared.buyerProfit k μ T b v' ≤ Shared.buyerProfit k μ T b' v' →
              (0 < μ {x | T x ≤ b} ∨ 0 < μ {x | T x ≤ b'}) → b ≤ b' := by
            intro k μ _ T hT hTi hk v v' b b' hv h1 h2 hpos
            have hms : ∀ c : ℝ, MeasurableSet {x | T x ≤ c} := fun c =>
              measurableSet_le hT measurable_const
            have form : ∀ c w : ℝ, Shared.buyerProfit k μ T c w =
                (w - k * c) * μ.real {x | T x ≤ c} - (1 - k) * ∫ x in {x | T x ≤ c}, T x ∂μ := by
              intro c w
              have e : Shared.buyerProfit k μ T c w =
                  ∫ x in {x | T x ≤ c}, ((w - k * c) - (1 - k) * T x) ∂μ := by
                rw [← integral_indicator (hms c)]
                unfold Shared.buyerProfit
                congr 1
                funext x
                simp only [indicator, mem_setOf_eq]
                split_ifs <;> ring
              rw [e, integral_sub (integrable_const _) ((hTi.integrableOn).const_mul _),
                integral_const_mul]
              simp [mul_comm]
            by_contra hlt
            push Not at hlt
            have hsub : {x | T x ≤ b'} ⊆ {x | T x ≤ b} := fun x hx =>
              le_trans (show T x ≤ b' from hx) hlt.le
            rw [form, form] at h1 h2
            have hG : μ.real {x | T x ≤ b} ≤ μ.real {x | T x ≤ b'} := by
              by_contra hc
              push Not at hc
              nlinarith [mul_pos (sub_pos.2 hv) (sub_pos.2 hc)]
            have hG' : μ {x | T x ≤ b} ≤ μ {x | T x ≤ b'} :=
              (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 hG
            have hae : ({x | T x ≤ b'} : Set ℝ) =ᵐ[μ] {x | T x ≤ b} :=
              ae_eq_of_subset_of_measure_ge hsub hG' (hms b').nullMeasurableSet (measure_ne_top _ _)
            have hI : ∫ x in {x | T x ≤ b'}, T x ∂μ = ∫ x in {x | T x ≤ b}, T x ∂μ :=
              setIntegral_congr_set hae
            have hGe : μ.real {x | T x ≤ b'} = μ.real {x | T x ≤ b} :=
              measureReal_congr hae
            have hp : 0 < μ {x | T x ≤ b} := by
              rcases hpos with h | h
              · exact h
              · exact h.trans_le (measure_mono hsub)
            have hp' : 0 < μ.real {x | T x ≤ b} := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
            rw [hI, hGe] at h1
            nlinarith [mul_pos (mul_pos hk (sub_pos.2 hlt)) hp']
          have conv : ∀ s v : ℝ, Shared.sellerProfit k μs B s v =
              Shared.buyerProfit (1 - k) μs (fun x => -B x) (-s) (-v) := by
            intro s v
            unfold Shared.sellerProfit Shared.buyerProfit
            congr 1
            funext x
            simp only [neg_le_neg_iff]
            split_ifs <;> ring
          obtain ⟨hb, hs⟩ := heq
          refine ⟨fun v hv v' hv' hlt hk hpos => ?_, fun v hv v' hv' hlt hk hpos => ?_⟩
          · exact key k μb S hSmeas hSint hk v v' _ _ hlt (hb v hv _) (hb v' hv' _) hpos
          · have h1 := hs v' hv' (S v)
            have h2 := hs v hv (S v')
            rw [conv, conv] at h1 h2
            have := key (1 - k) μs (fun x => -B x) hBmeas.neg hBint.neg (by linarith) (-v') (-v)
              (-S v') (-S v) (by linarith) h1 h2 (by
                simp only [neg_le_neg_iff]
                exact hpos.symm)
            linarith
