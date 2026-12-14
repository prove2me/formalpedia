-- Prove2me | solution 1 for AnalystRanking.Revelation.lemma_1_benchmark_most_informative
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:34:24.840484+00:00
-- url     : https://prove2.me/submissions/a13502e4-f07b-4d34-907c-d59b8b2ec540

import Mathlib
import Definitions.hex_88.hex_14.Def_AnalystRanking_Revelation_IsBenchEq
import Definitions.hex_d4.hex_5b.Def_AnalystRanking_Revelation_IsMostInformative

open AnalystRanking.Revelation

theorem solution (W q γ : ℝ) (hγ1 : 1 / 2 < γ) (hγ2 : γ < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hW : 0 < W) :
    (1 - γ ≤ q → q ≤ γ → IsMostInformative (IsBenchEq W q γ) (1, 1)) ∧
    (q < 1 - γ ∨ γ < q →
      ∃ e : ℝ × ℝ, IsMostInformative (IsBenchEq W q γ) e ∧ e.1 = 1 - e.2) := by
  have hγ0 : 0 < γ := by linarith only [hγ1]
  have hγ' := sub_pos.mpr hγ2
  have hq' := sub_pos.mpr hq1
  have scale (s : Bool) : 0 < W / sigProbMarg q γ s := by
    apply div_pos hW
    cases s <;> simp [sigProbMarg, prior, sigMarg] <;> positivity
  -- The slope in each type's probability of reporting its signal.
  have dh : benchPay W q γ true true - benchPay W q γ true false =
      (q - (1 - γ)) * (W / sigProbMarg q γ true) := by
    unfold benchPay
    rw [← sub_div, ← mul_div_assoc]
    congr 1
    simp [prior, sigMarg, accPay]
    ring
  have dl : benchPay W q γ false false - benchPay W q γ false true =
      (γ - q) * (W / sigProbMarg q γ false) := by
    unfold benchPay
    rw [← sub_div, ← mul_div_assoc]
    congr 1
    simp [prior, sigMarg, accPay]
    ring
  have highOne (h : 1 - γ ≤ q) : 0 ≤ benchPay W q γ true true - benchPay W q γ true false := by
    rw [dh]
    exact mul_nonneg (sub_nonneg.mpr h) (scale true).le
  have lowOne (h : q ≤ γ) : 0 ≤ benchPay W q γ false false - benchPay W q γ false true := by
    rw [dl]
    exact mul_nonneg (sub_nonneg.mpr h) (scale false).le
  -- A nonnegative slope permits 1, whereas a negative slope forces 0.
  have bestOne {a b : ℝ} (h : 0 ≤ a - b) (t : ℝ) (_ : 0 ≤ t) (ht : t ≤ 1) :
      t * a + (1 - t) * b ≤ 1 * a + (1 - 1) * b := by
    linarith only [mul_nonneg (sub_nonneg.mpr ht) h]
  have bestZero {a b : ℝ} (h : a - b < 0) (t : ℝ) (ht : 0 ≤ t) (_ : t ≤ 1) :
      t * a + (1 - t) * b ≤ 0 * a + (1 - 0) * b := by
    linarith only [mul_nonpos_of_nonneg_of_nonpos ht h.le]
  have forceZero {a b x : ℝ} (h : a - b < 0)
      (best : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        t * a + (1 - t) * b ≤ x * a + (1 - x) * b) : x ≤ 0 := by
    by_contra! hx
    linarith only [best 0 le_rfl zero_le_one, mul_neg_of_pos_of_neg hx h]
  constructor
  · intro hleft hright
    refine ⟨⟨zero_le_one, le_rfl, zero_le_one, le_rfl, by norm_num,
      bestOne (highOne hleft), bestOne (lowOne hright)⟩, ?_⟩
    rintro σ ⟨_, hh, _, hl, _⟩
    exact ⟨hh, hl⟩
  · rintro (hleft | hright)
    · have hn : benchPay W q γ true true - benchPay W q γ true false < 0 := by
        rw [dh]
        exact mul_neg_of_neg_of_pos (sub_neg.mpr hleft) (scale true)
      have hl := lowOne (by linarith only [hγ1, hleft])
      refine ⟨(0, 1), ⟨⟨le_rfl, zero_le_one, zero_le_one, le_rfl, by norm_num,
        bestZero hn, bestOne hl⟩, ?_⟩, by norm_num⟩
      rintro σ ⟨_, _, _, hσl, _, bh, _⟩
      exact ⟨forceZero hn bh, hσl⟩
    · have hn : benchPay W q γ false false - benchPay W q γ false true < 0 := by
        rw [dl]
        exact mul_neg_of_neg_of_pos (sub_neg.mpr hright) (scale false)
      have hh := highOne (by linarith only [hγ1, hright])
      refine ⟨(1, 0), ⟨⟨zero_le_one, le_rfl, le_rfl, zero_le_one, by norm_num,
        bestOne hh, bestZero hn⟩, ?_⟩, by norm_num⟩
      rintro σ ⟨_, hσh, _, _, _, _, bl⟩
      exact ⟨hσh, forceZero hn bl⟩
