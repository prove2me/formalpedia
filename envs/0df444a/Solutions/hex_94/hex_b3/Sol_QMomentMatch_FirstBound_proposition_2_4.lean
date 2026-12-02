-- Prove2me | solution 1 for QMomentMatch.FirstBound.proposition_2_4
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-01T15:14:34.134015+00:00
-- url     : https://prove2.me/submissions/504739ce-5f01-405c-89f8-baaaed1017fb

import Mathlib
import Definitions.hex_63.hex_0a.Def_QMomentMatch_FirstBound_Basic

open QMomentMatch QMomentMatch.FirstBound
/- A is an explicit parameter of the lemmas below, mirroring the `Fin (A + 1)` binders. -/
variable (A : ℕ)

namespace P2MHole01_2bae281c
theorem solution (A : ℕ) (X : Fin (A + (1 : ℕ)) → ℝ) (hX : IsPosFreqStat X) (hA : (1 : ℕ) ≤ A) (j : ℕ)
  (hj : (1 : ℕ) ≤ j) : (0 : ℝ) < moment X j := by
  have hnn : ∀ a, 0 ≤ X a := hX.1.1
  have hsum : ∑ a : Fin (A + 1), X a = 1 := hX.1.2
  have hX0 : X 0 = 0 := hX.2
  have hpos : ∑ s : Fin (A + 1), X s ≤ moment X j := by
    dsimp [moment]
    apply Finset.sum_le_sum
    intro s _
    by_cases hs : (s : ℕ) = 0
    · have h0 : s = 0 := Fin.eq_of_val_eq (by simpa using hs)
      rw [h0, hX0]
      simp
    · have hspos : 0 < (s : ℕ) := Nat.pos_of_ne_zero hs
      calc
        X s = X s * (↑(1 : ℕ) : ℝ) := by simp
        _ ≤ X s * (↑((s : ℕ) ^ j) : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.one_le_pow j _ hspos)) (hnn s)
        _ = X s * ((s : ℕ) : ℝ) ^ j := by rw [Nat.cast_pow]
  calc
    (0 : ℝ) < 1 := by norm_num
    _ = ∑ s : Fin (A + 1), X s := by rw [← hsum]
    _ ≤ moment X j := hpos
end P2MHole01_2bae281c

/-- A positive frequency statistic (probability vector, no mass at 0, `A ≥ 1`) has strictly
  positive moments of every order `j ≥ 1`: pointwise `s^j ≥ s ≥ 1` on the support and
  `X 0 = 0`, hence `moment X j ≥ moment X 1 ≥ ∑ s, X s = 1`. -/
theorem moment_pos (X : Fin (A + 1) → ℝ) (hX : IsPosFreqStat X) (hA : 1 ≤ A)
    (j : ℕ) (hj : 1 ≤ j) : 0 < moment X j := by
  (first | exact P2MHole01_2bae281c.solution A X hX hA j hj | (apply P2MHole01_2bae281c.solution <;> assumption))

namespace P2MHole02_53f1020e
theorem solution (A : ℕ) (X : Fin (A + (1 : ℕ)) → ℝ) (j : ℕ) (hj : (1 : ℕ) ≤ j) :
  moment (meanOne X) j = moment X j / moment X (1 : ℕ) := by
  have hterm (s : Fin (A + 1)) :
      meanOne X s * ((s : ℕ) : ℝ) ^ j = (X s * ((s : ℕ) : ℝ) ^ j) * (moment X 1)⁻¹ := by
    dsimp [meanOne]
    split_ifs with hz
    · -- hz : (s : ℕ) = 0, hence ((s : ℕ) : ℝ) ^ j = 0 since 1 ≤ j
      have hj0 : ((s : ℕ) : ℝ) ^ j = 0 := by
        rw [hz, Nat.cast_zero]
        exact zero_pow (by omega)
      simp [hj0]
    · rw [div_eq_mul_inv]
      ac_rfl
  dsimp [moment]
  rw [Finset.sum_congr rfl (fun s _ => hterm s)]
  rw [← Finset.sum_mul, div_eq_mul_inv]
  rfl
end P2MHole02_53f1020e

-- riskiest
/-- For every law `X` (no hypothesis needed) and every order `j ≥ 1`, the `j`-th moment of the
  mean-one statistic is the `j`-th moment of `X` divided by the mean: the `0`-coordinate
  contributes nothing (`0^j = 0`), and for `s ≥ 1` we have `(meanOne X) s = X s / moment X 1`. -/
theorem moment_meanOne_eq (X : Fin (A + 1) → ℝ) (j : ℕ) (hj : 1 ≤ j) :
    moment (meanOne X) j = moment X j / moment X 1 := by
  (first | exact P2MHole02_53f1020e.solution A X j hj | (apply P2MHole02_53f1020e.solution <;> assumption))

/-- For a positive frequency statistic `X`, the mean-one statistic has mean exactly 1:
  the definition at `j = 1` plus `moment X 1 ≠ 0`. -/
theorem moment_meanOne_one (X : Fin (A + 1) → ℝ) (hX : IsPosFreqStat X) (hA : 1 ≤ A) :
    moment (meanOne X) 1 = 1 := by
  rw [moment_meanOne_eq A X 1 (by norm_num),
      div_self (ne_of_gt (moment_pos A X hX hA 1 (by norm_num)))]

/-- Cross-multiplication for the equivalence: with `a ≠ 0`, `b ≠ 0`, `d ≠ 0`,
  `a / b = c / d ↔ c / a = d / b` (both sides are the same product equation). -/
theorem div_cross_iff (a b c d : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ c / a = d / b := by
  rw [div_eq_div_iff hb hd, div_eq_div_iff ha hb]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- Proposition 2.4 (Normalization of moments), p. 13. -/
theorem solution (A : ℕ) (hA : 1 ≤ A) (X₀ X₁ : Fin (A + 1) → ℝ)
    (hX₀ : IsPosFreqStat X₀) (hX₁ : IsPosFreqStat X₁) :
    (∀ X ∈ ({X₀, X₁} : Set (Fin (A + 1) → ℝ)),
      (∀ j : ℕ, 1 ≤ j → moment (meanOne X) j = moment X j / moment X 1) ∧
        moment (meanOne X) 1 = 1) ∧
    ∀ j : ℕ, 1 ≤ j →
      (moment (meanOne X₀) j = moment (meanOne X₁) j ↔
        moment X₁ j / moment X₀ j = moment X₁ 1 / moment X₀ 1) := by
  refine' ⟨fun X hX => ⟨fun j hj => _, _⟩, _⟩
  · -- first conjunct, `j`-part, for `X ∈ {X₀, X₁}`
    have hmem : X = X₀ ∨ X = X₁ := by
      exact Or.symm (Or.symm hX)
    rcases hmem with (hX0 | hX1)
    · rw [hX0]
      exact moment_meanOne_eq A X₀ j hj
    · rw [hX1]
      exact moment_meanOne_eq A X₁ j hj
  · -- first conjunct, `= 1` part
    have hmem : X = X₀ ∨ X = X₁ := by
      exact Or.symm (Or.symm hX)
    rcases hmem with (hX0 | hX1)
    · rw [hX0]
      exact moment_meanOne_one A X₀ hX₀ hA
    · rw [hX1]
      exact moment_meanOne_one A X₁ hX₁ hA
  · -- second conjunct
    intro j hj
    have hL : moment (meanOne X₀) j = moment X₀ j / moment X₀ 1 := moment_meanOne_eq A X₀ j hj
    have hR : moment (meanOne X₁) j = moment X₁ j / moment X₁ 1 := moment_meanOne_eq A X₁ j hj
    have hpos0j : 0 < moment X₀ j := moment_pos A X₀ hX₀ hA j hj
    have hpos0 : 0 < moment X₀ 1 := moment_pos A X₀ hX₀ hA 1 (by norm_num)
    have hpos1 : 0 < moment X₁ 1 := moment_pos A X₁ hX₁ hA 1 (by norm_num)
    rw [hL, hR]
    exact div_cross_iff (moment X₀ j) (moment X₀ 1) (moment X₁ j) (moment X₁ 1)
      (ne_of_gt hpos0j) (ne_of_gt hpos0) (ne_of_gt hpos1)
