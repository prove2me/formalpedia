-- Prove2me | solution 1 for AnalystRanking.Revelation.claim_4_A2_semi_separating_more_informative
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:59:02.551393+00:00
-- url     : https://prove2.me/submissions/0eb6e2db-0df9-4893-b049-f368681efa11

import Mathlib
import Definitions.hex_98.hex_a4.Def_AnalystRanking_Revelation_IsCompEq
import Definitions.hex_79.hex_16.Def_AnalystRanking_Revelation_phiConvexity

open AnalystRanking.Revelation

private lemma low_indifferent {w1 w0 w2 q γ ρ x y : ℝ}
    (hy0 : 0 < y) (hy1 : y < 1) (he : IsCompEq w1 w0 w2 q γ ρ (x, y)) :
    interimPay w1 w0 w2 q γ ρ (x, y) false false =
      interimPay w1 w0 w2 q γ ρ (x, y) false true := by
  have br := he.2.2.2.2.2.2
  apply le_antisymm
  · apply (mul_le_mul_iff_right₀ (sub_pos.mpr hy1)).mp
    linarith only [br 1 zero_le_one le_rfl]
  · apply (mul_le_mul_iff_right₀ hy0).mp
    linarith only [br 0 le_rfl zero_le_one]

private noncomputable def lowWeight (q γ ρ : ℝ) (t : Bool) : ℝ :=
  prior q true * sigProb γ ρ true false t + prior q false * sigProb γ ρ false false t

private lemma low_gap_difference (w1 w0 w2 q γ ρ a b c : ℝ) :
    (interimPay w1 w0 w2 q γ ρ (1, a) false false -
      interimPay w1 w0 w2 q γ ρ (1, a) false true) -
    (interimPay w1 w0 w2 q γ ρ (b, c) false false -
      interimPay w1 w0 w2 q γ ρ (b, c) false true) =
    ((w1 - w0) - (w0 - w2)) *
      (lowWeight q γ ρ true * (1 - b) + lowWeight q γ ρ false * (c - a)) /
        sigProbMarg q γ false := by
  simp only [interimPay, ← sub_div, Fintype.sum_bool]
  congr 1
  simp [lowWeight, fprob, rankPay]
  ring

theorem solution (γ ρ q w1 w0 w2 : ℝ) (hγ1 : 1 / 2 < γ) (hγ2 : γ < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1)
    (hw20 : w2 < w0) (hw01 : w0 < w1) (hφ : 1 < phiConvexity w1 w0 w2) (hρ : 0 < ρ) :
    ∀ a b c : ℝ, 0 < a → a < 1 → 0 < b → b < 1 → 0 < c → c < 1 →
      IsCompEq w1 w0 w2 q γ ρ (1, a) → IsCompEq w1 w0 w2 q γ ρ (b, c) → b ≤ 1 ∧ c ≤ a := by
  intro a b c ha0 ha1 hb0 hb1 hc0 hc1 ea ebc
  clear hρ0 hw01 hb0
  refine ⟨hb1.le, ?_⟩
  by_contra! hac
  have hγ : 0 < γ := by linarith only [hγ1]
  have hγ' := sub_pos.mpr hγ2
  have hq' := sub_pos.mpr hq1
  have hD : 0 < (w1 - w0) - (w0 - w2) := by
    unfold phiConvexity at hφ
    exact sub_pos.mpr (by simpa using (lt_div_iff₀ (sub_pos.mpr hw20)).mp hφ)
  have hm : 0 < sigProbMarg q γ false := by
    simp [sigProbMarg, prior, sigMarg]
    positivity
  have hh : 0 ≤ lowWeight q γ ρ true := by
    have h : lowWeight q γ ρ true = (1 - ρ) * γ * (1 - γ) := by
      simp [lowWeight, prior, sigProb, sigMarg]
      ring
    rw [h]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hρ1) hγ.le) hγ'.le
  have hl : 0 < lowWeight q γ ρ false := by
    simp [lowWeight, prior, sigProb, sigMarg]
    positivity
  have hsum := add_pos_of_nonneg_of_pos (mul_nonneg hh (sub_nonneg.mpr hb1.le))
    (mul_pos hl (sub_pos.mpr hac))
  have hgap := div_pos (mul_pos hD hsum) hm
  rw [← low_gap_difference, low_indifferent ha0 ha1 ea, low_indifferent hc0 hc1 ebc] at hgap
  simp at hgap
