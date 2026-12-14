-- Prove2me | solution 1 for AnalystRank.Informativeness.claim_1_B1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:05:27.87047+00:00
-- url     : https://prove2.me/submissions/575752e7-a852-4e4c-a829-a40d3fde76e6

import Mathlib
import Definitions.hex_b1.hex_03.Def_AnalystRank_Informativeness_Model

open Set AnalystRank.Informativeness

private lemma truthful_gain (γ ρ w1 w0 w2 q : ℝ) (s : Bool) :
    dU (rankPay w1 w0 w2) q γ ρ (1, 1) s =
      ((γ ^ 2 + chi γ ρ) * (w0 - w2) + (γ * (1 - γ) - chi γ ρ) * (w1 - w0) -
        (if s then 1 - q else q) * ((1 - γ) * (w1 - w0) + γ * (w0 - w2))) /
      sigProb q γ ρ s := by
  unfold dU condPay
  rw [← sub_div]
  apply congrArg (fun x => x / sigProb q γ ρ s)
  cases s <;> simp [prior, sigLaw, fcast, rankPay] <;> ring

theorem solution (γ ρ w1 w0 w2 : ℝ) (hγ0 : 1 / 2 < γ) (hγ1 : γ < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hw1 : w0 < w1) (hw2 : w2 < w0) :
    (ρ = 0 → qmin γ ρ (phi w1 w0 w2) = γ) ∧
    0 < qmin γ ρ (phi w1 w0 w2) ∧ qmin γ ρ (phi w1 w0 w2) < 1 ∧
    ∀ q ∈ Ioo (0 : ℝ) 1,
      (0 ≤ dU (rankPay w1 w0 w2) q γ ρ (1, 1) true ↔ 1 - qmin γ ρ (phi w1 w0 w2) ≤ q) ∧
      (0 ≤ dU (rankPay w1 w0 w2) q γ ρ (1, 1) false ↔ q ≤ qmin γ ρ (phi w1 w0 w2)) := by
  have hg : 0 < γ := by linarith
  have hgc := sub_pos.mpr hγ1
  have hx := sub_pos.mpr hw1
  have hy := sub_pos.mpr hw2
  have hc : 0 ≤ chi γ ρ := by unfold chi; positivity
  have hm : 0 ≤ γ * (1 - γ) - chi γ ρ := by
    rw [show γ * (1 - γ) - chi γ ρ = (1 - ρ) * γ * (1 - γ) by unfold chi; ring]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hρ1) hg.le) hgc.le
  let A := (γ ^ 2 + chi γ ρ) * (w0 - w2) + (γ * (1 - γ) - chi γ ρ) * (w1 - w0)
  let D := (1 - γ) * (w1 - w0) + γ * (w0 - w2)
  have hD : 0 < D := by dsimp [D]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hAD : A < D := by
    rw [← sub_pos, show D - A = ((1 - γ) ^ 2 + chi γ ρ) * (w1 - w0) +
        (γ * (1 - γ) - chi γ ρ) * (w0 - w2) by dsimp [D, A]; ring]
    positivity
  have hmin : qmin γ ρ (phi w1 w0 w2) = A / D := by
    have hp : 0 < phi w1 w0 w2 := div_pos hx hy
    have he : 0 < (1 - γ) * phi w1 w0 w2 + γ := by positivity
    have hf : phi w1 w0 w2 * (w0 - w2) = w1 - w0 := div_mul_cancel₀ _ hy.ne'
    have hd : ((1 - γ) * phi w1 w0 w2 + γ) * (w0 - w2) = D := by
      rw [add_mul, mul_assoc, hf]
    have hr : ((phi w1 w0 w2 - 1) / ((1 - γ) * phi w1 w0 w2 + γ)) * D =
        (w1 - w0) - (w0 - w2) := by
      rw [← hd, ← mul_assoc, div_mul_cancel₀ _ he.ne', sub_mul, hf, one_mul]
    unfold qmin
    rw [eq_div_iff hD.ne', sub_mul, mul_assoc (chi γ ρ), hr]
    dsimp [A, D]
    ring
  refine ⟨?_, hmin.symm ▸ div_pos hA hD, ?_, ?_⟩
  · intro hr
    simp [qmin, chi, hr]
  · rw [hmin, div_lt_one hD]
    exact hAD
  · rintro q ⟨hq0, hq1⟩
    have hqc := sub_pos.mpr hq1
    have test (s : Bool) : 0 ≤ dU (rankPay w1 w0 w2) q γ ρ (1, 1) s ↔
        (if s then 1 - q else q) ≤ qmin γ ρ (phi w1 w0 w2) := by
      have hprob : 0 < sigProb q γ ρ s := by
        have hform : sigProb q γ ρ s =
            (if s then q else 1 - q) * γ + (if s then 1 - q else q) * (1 - γ) := by
          cases s <;> simp [sigProb, prior, sigLaw] <;> ring
        rw [hform]
        split <;> positivity
      rw [truthful_gain, le_div_iff₀ hprob, zero_mul, sub_nonneg, hmin, le_div_iff₀ hD]
    exact ⟨(test true).trans sub_le_comm, test false⟩
