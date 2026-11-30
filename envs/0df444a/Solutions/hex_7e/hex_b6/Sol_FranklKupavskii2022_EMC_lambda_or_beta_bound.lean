-- Prove2me | solution 1 for FranklKupavskii2022.EMC.lambda_or_beta_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:08:09.080778+00:00
-- url     : https://prove2.me/submissions/8ce2fa73-033f-4171-a47b-6712b8b20966

import Mathlib
import Definitions.hex_04.hex_dc.Def_FranklKupavskii2022_EMC_matchingNumber
import Definitions.hex_89.hex_78.Def_FranklKupavskii2022_EMC_emcMax
import Definitions.hex_4a.hex_47.Def_FranklKupavskii2022_EMC_IsInitial
import Definitions.hex_69.hex_0d.Def_FranklKupavskii2022_EMC_trace
import Theorems.hex_f0.hex_a1.Thm_FranklKupavskii2022_EMC_trace_empty_bound_of_emc

open FinsetFamily FranklKupavskii2022.EMC

theorem solution :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ k : ℕ, 4 ≤ k → ∀ n : ℕ,
        n = ⌈(s : ℝ) + (1666 / 1000 + ε) * s * ((k : ℝ) - 1)⌉₊ →
        emcMax (n - s - 1) (k - 1) s =
          (n - s - 1).choose (k - 1) - (n - s - 1 - s).choose (k - 1) →
        ∀ F : Finset (Finset ℕ), F ⊆ (Finset.Icc 1 n).powersetCard k → IsInitial n k F →
        matchingNumber F ≤ s →
        ∀ q' lam β : ℝ,
          q' * ((∂ (trace s F ∅)).card : ℝ) = ((trace s F ∅).card : ℝ) →
          0 < lam → 0 < β →
          ((∂ (trace s F ∅)).card : ℝ) = lam * ((n - s - 1).choose (k - 1) : ℝ) →
          ((trace s F ∅).card : ℝ) = β * ((n - s - 1).choose k : ℝ) →
          lam ≤ s * (1666 / 1000 - 1) / (q' * (1666 / 1000)) ∨
            β ≤ (1666 / 1000 - 1) * k / ((1666 / 1000) ^ 2 * ((k : ℝ) - 1)) - ε := by
  obtain ⟨s₁, hs₁⟩ := trace_empty_bound_of_emc
  refine ⟨1 / 2000, by norm_num, fun ε hε hε0 => ⟨max s₁ 10, fun s hs k hk n hn hemc F hF hinit hν
    q' lam β hq hlam hβ hsh htr => ?_⟩⟩
  have hs1 : s₁ ≤ s := le_trans (le_max_left _ _) hs
  have hs10 : (10 : ℝ) ≤ s := by exact_mod_cast le_trans (le_max_right _ _) hs
  have hkr : (4 : ℝ) ≤ k := by exact_mod_cast hk
  set X : ℝ := (s : ℝ) + (1666 / 1000 + ε) * s * ((k : ℝ) - 1) with hX
  have hX0 : 0 ≤ X := by
    have : 0 ≤ (1666 / 1000 + ε) * s * ((k : ℝ) - 1) :=
      mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by linarith)
    linarith
  have hnge : X ≤ n := by rw [hn]; exact Nat.le_ceil _
  have hnlt : (n : ℝ) < X + 1 := by rw [hn]; exact Nat.ceil_lt_add_one hX0
  have hsK : (0 : ℝ) ≤ s * ((k : ℝ) - 1) := mul_nonneg (by positivity) (by linarith)
  have hsn : s + 1 ≤ n := by
    have : (s : ℝ) + 1 ≤ n := by
      have : (1 : ℝ) ≤ (1666 / 1000 + ε) * s * ((k : ℝ) - 1) := by
        have : (1:ℝ) ≤ s * ((k : ℝ) - 1) := by nlinarith
        nlinarith
      linarith
    exact_mod_cast this
  have hm : ((n - s - 1 : ℕ) : ℝ) = (n : ℝ) - s - 1 := by
    push_cast [Nat.sub_sub, hsn]; ring
  have e1 : ε * (s * ((k : ℝ) - 1)) ≤ 1 / 2000 * (s * ((k : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_right hε0 hsK
  have e2 : 0 ≤ ε * (s * ((k : ℝ) - 1)) := mul_nonneg hε.le hsK
  have hlo : (1666 / 1000 : ℝ) * s * ((k : ℝ) - 1) - 1 ≤ ((n - s - 1 : ℕ) : ℝ) := by
    rw [hm]; nlinarith
  have hhi : ((n - s - 1 : ℕ) : ℝ) ≤ 5 / 3 * s * ((k : ℝ) - 1) := by
    rw [hm]; nlinarith
  have hb := hs₁ s hs1 k (by omega) n hlo hhi hemc F hF hinit hν
  have hmk : k ≤ n - s - 1 := by
    have h1 : (k : ℝ) ≤ (1666 / 1000 : ℝ) * s * ((k : ℝ) - 1) - 1 := by nlinarith
    exact Nat.cast_le.mp (h1.trans hlo)
  -- |∂| > 0
  have hC : (0 : ℝ) ≤ ((n - s - 1).choose (k - 1) : ℝ) := by positivity
  have hshpos : 0 < ((∂ (trace s F ∅)).card : ℝ) := by
    rw [hsh]
    rcases hC.lt_or_eq with h | h
    · exact mul_pos hlam h
    · exfalso
      have h0 : 0 < (n - s - 1).choose (k - 1) := Nat.choose_pos (by omega)
      have h1 : (0 : ℝ) < ((n - s - 1).choose (k - 1) : ℝ) := Nat.cast_pos.mpr h0
      linarith
  left
  -- q' = |F∅| / |∂|
  have hq' : q' = ((trace s F ∅).card : ℝ) / ((∂ (trace s F ∅)).card : ℝ) := by
    field_simp; linarith
  rcases (show (0:ℝ) ≤ ((trace s F ∅).card : ℝ) by positivity).lt_or_eq with htp | hte
  · have hqpos : 0 < q' := by rw [hq']; positivity
    rw [le_div_iff₀ (by positivity)]
    have : lam * (q' * (1666 / 1000)) * ((n - s - 1).choose (k - 1) : ℝ) =
        (1666 / 1000) * ((trace s F ∅).card : ℝ) := by
      rw [← hq, hsh]; ring
    have hCpos : (0 : ℝ) < ((n - s - 1).choose (k - 1) : ℝ) := by
      rcases hC.lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero] at hsh; linarith
    by_contra hcon
    push Not at hcon
    have := mul_lt_mul_of_pos_right hcon hCpos
    nlinarith
  · exfalso
    have : β * ((n - s - 1).choose k : ℝ) = 0 := by rw [← htr, ← hte]
    have h0 : 0 < (n - s - 1).choose k := Nat.choose_pos hmk
    have h1 : (0 : ℝ) < ((n - s - 1).choose k : ℝ) := Nat.cast_pos.mpr h0
    exact absurd this (ne_of_gt (mul_pos hβ h1))
