-- Prove2me | solution 1 for UnbiasedTimeAvg.lemma_F_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T18:07:26.323143+00:00
-- url     : https://prove2.me/submissions/85a10c0e-04cf-4e16-a862-196b65085010

import Mathlib
import Definitions.hex_d9.hex_cf.Def_UnbiasedTimeAvg_A1Sequence
import Definitions.hex_9c.hex_ea.Def_UnbiasedTimeAvg_nuBar
import Definitions.hex_66.hex_82.Def_UnbiasedTimeAvg_nuKL
import Theorems.hex_4d.hex_29.Thm_UnbiasedTimeAvg_proposition_C_1

open UnbiasedTimeAvg

theorem solution {ν : ℕ → ℝ} (hν : A1Sequence ν) (b' k : ℕ) (hk : 1 ≤ k) (hb' : 2 * b' ≤ k) :
    (∀ l : ℕ, (k : ℝ) * nuKL ν b' k l ≤ 2 * (nuBar ν (b' / 2)) ^ 2) ∧
    (∀ l : ℕ, 2 ≤ l → (k : ℝ) * nuKL ν b' k l
      ≤ (2 : ℝ) ^ ((3 : ℤ) - l) * (nuBar ν (k * 2 ^ (l - 2)) - nuBar ν (k * 2 ^ (l - 1))) ^ 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkb'_pos : (0 : ℝ) < (k : ℝ) - (b' : ℝ) := by
    have : (2 : ℝ) * (b' : ℝ) ≤ (k : ℝ) := by exact_mod_cast hb'
    linarith
  have hkb'_half : (k : ℝ) ≤ 2 * ((k : ℝ) - (b' : ℝ)) := by
    have : (2 : ℝ) * (b' : ℝ) ≤ (k : ℝ) := by exact_mod_cast hb'
    linarith
  constructor
  · intro l
    have h2l : 1 ≤ 2 ^ l := Nat.one_le_two_pow
    have hk2l : k ≤ k * 2 ^ l := Nat.le_mul_of_pos_right k (by omega)
    have hsub : Finset.Ico (b' + k * (2 ^ l - 1)) (k * 2 ^ l) ⊆
        Finset.Icc (2 * (b' / 2)) (k * 2 ^ l - 1) := by
      intro i hi
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hi ⊢
      omega
    have hsum_le : ∑ i ∈ Finset.Ico (b' + k * (2 ^ l - 1)) (k * 2 ^ l), ν i ≤
        ∑ i ∈ Finset.Icc (2 * (b' / 2)) (k * 2 ^ l - 1), ν i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => (hν.pos i).le)
    have hC1 : ∑ i ∈ Finset.Icc (2 * (b' / 2)) (k * 2 ^ l - 1), ν i ≤
        (nuBar ν (b' / 2)) ^ 2 :=
      proposition_C_1 hν (b' / 2) (k * 2 ^ l - 1) (by omega)
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.Ico (b' + k * (2 ^ l - 1)) (k * 2 ^ l), ν i :=
      Finset.sum_nonneg (fun i _ => (hν.pos i).le)
    unfold nuKL
    have h1 : (k : ℝ) * ((∑ i ∈ Finset.Ico (b' + k * (2 ^ l - 1)) (k * 2 ^ l), ν i) /
        ((k : ℝ) - (b' : ℝ))) ≤
        2 * (∑ i ∈ Finset.Ico (b' + k * (2 ^ l - 1)) (k * 2 ^ l), ν i) := by
      rw [mul_div_assoc', div_le_iff₀ hkb'_pos]
      nlinarith
    linarith
  · intro l hl
    have h2l1 : 2 ^ (l - 1) ≤ 2 ^ l - 1 := by
      have hpow : 2 ^ l = 2 * 2 ^ (l - 1) := by
        conv_lhs => rw [show l = (l - 1) + 1 by omega, pow_succ']
      have hpos : 1 ≤ 2 ^ (l - 1) := Nat.one_le_two_pow
      omega
    have hnuKL_le : nuKL ν b' k l ≤ ν (k * 2 ^ (l - 1)) := by
      unfold nuKL
      rw [div_le_iff₀ hkb'_pos]
      have hsum_le : ∑ i ∈ Finset.Ico (b' + k * (2 ^ l - 1)) (k * 2 ^ l), ν i ≤
          ∑ _i ∈ Finset.Ico (b' + k * (2 ^ l - 1)) (k * 2 ^ l), ν (k * 2 ^ (l - 1)) := by
        apply Finset.sum_le_sum
        intro i hi
        simp only [Finset.mem_Ico] at hi
        apply hν.antitone
        have hmul : k * 2 ^ (l - 1) ≤ k * (2 ^ l - 1) := Nat.mul_le_mul_left k h2l1
        omega
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum_le
      have hcard : k * 2 ^ l - (b' + k * (2 ^ l - 1)) = k - b' := by
        have h2l : 1 ≤ 2 ^ l := Nat.one_le_two_pow
        have hmul : k * 2 ^ l = k * (2 ^ l - 1) + k := by
          calc k * 2 ^ l = k * ((2 ^ l - 1) + 1) := by congr 1; omega
            _ = k * (2 ^ l - 1) + k := by ring
        omega
      rw [hcard, Nat.cast_sub (by omega : b' ≤ k)] at hsum_le
      linarith
    -- Now lower bound nuBar ν (k * 2 ^ (l - 2)) - nuBar ν (k * 2 ^ (l - 1))
    have hdiff_bound : ∀ a : ℕ, 0 < a →
        (a : ℝ) / 2 * ν (2 * a) ≤ (nuBar ν a - nuBar ν (2 * a)) ^ 2 := by
      intro a ha_pos
      have hdiff_eq : nuBar ν a - nuBar ν (2 * a) =
          ∑ i ∈ Finset.range a, Real.sqrt (ν (i + a) / (((i + a : ℕ) : ℝ) + 1)) := by
        unfold nuBar
        have hsum_shift : Summable (fun i : ℕ => Real.sqrt (ν (i + a) / (((i + a : ℕ) : ℝ) + 1))) :=
          (summable_nat_add_iff a).mpr hν.summable_sqrt
        have hsplit := hsum_shift.sum_add_tsum_nat_add a
        have htail : (∑' i : ℕ, Real.sqrt (ν (i + a + a) / (((i + a + a : ℕ) : ℝ) + 1))) =
            ∑' i : ℕ, Real.sqrt (ν (i + 2 * a) / (((i + 2 * a : ℕ) : ℝ) + 1)) := by
          congr 1
          ext i
          have hi : i + a + a = i + 2 * a := by omega
          rw [hi]
        linarith
      have hdiff_ge : (a : ℝ) * Real.sqrt (ν (2 * a) / (2 * (a : ℝ))) ≤
          nuBar ν a - nuBar ν (2 * a) := by
        rw [hdiff_eq]
        calc (a : ℝ) * Real.sqrt (ν (2 * a) / (2 * (a : ℝ)))
            = ∑ _i ∈ Finset.range a, Real.sqrt (ν (2 * a) / (2 * (a : ℝ))) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ i ∈ Finset.range a, Real.sqrt (ν (i + a) / (((i + a : ℕ) : ℝ) + 1)) := by
                apply Finset.sum_le_sum
                intro i hi
                rw [Finset.mem_range] at hi
                apply Real.sqrt_le_sqrt
                have hnum : ν (2 * a) ≤ ν (i + a) := hν.antitone (by omega)
                have hden : (((i + a : ℕ) : ℝ) + 1) ≤ 2 * (a : ℝ) := by
                  have : i + a + 1 ≤ 2 * a := by omega
                  exact_mod_cast this
                have hden_pos : (0 : ℝ) < ((i + a : ℕ) : ℝ) + 1 := by positivity
                exact div_le_div₀ (hν.pos _).le hnum hden_pos hden
      have hsq : ((a : ℝ) * Real.sqrt (ν (2 * a) / (2 * (a : ℝ)))) ^ 2 ≤
          (nuBar ν a - nuBar ν (2 * a)) ^ 2 := by
        exact pow_le_pow_left₀ (by positivity) hdiff_ge 2
      have ha_real_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
      have hsq_eval : ((a : ℝ) * Real.sqrt (ν (2 * a) / (2 * (a : ℝ)))) ^ 2 =
          (a : ℝ) / 2 * ν (2 * a) := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg (hν.pos _).le (by positivity))]
        field_simp
      linarith
    have ha_pos : 0 < k * 2 ^ (l - 2) := Nat.mul_pos (by omega) (by positivity)
    have h2a : k * 2 ^ (l - 1) = 2 * (k * 2 ^ (l - 2)) := by
      have hpow : 2 ^ (l - 1) = 2 * 2 ^ (l - 2) := by
        conv_lhs => rw [show l - 1 = (l - 2) + 1 by omega, pow_succ']
      rw [hpow]
      ring
    have hsq := hdiff_bound (k * 2 ^ (l - 2)) ha_pos
    -- Relate (k * 2 ^ (l - 2) : ℝ) / 2 to (k : ℝ) * (2 : ℝ) ^ ((l : ℤ) - 3)
    have hpow_rel : (2 : ℝ) ^ ((3 : ℤ) - (l : ℤ)) * (((k * 2 ^ (l - 2) : ℕ) : ℝ) / 2) = (k : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hcast : ((2 : ℝ) ^ (l - 2)) = (2 : ℝ) ^ (((l : ℤ) - 2)) := by
        rw [← zpow_natCast]
        congr 1
        omega
      rw [hcast]
      have hdiv2 : (2 : ℝ) ^ ((l : ℤ) - 2) / 2 = (2 : ℝ) ^ ((l : ℤ) - 3) := by
        rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; omega
      calc (2 : ℝ) ^ ((3 : ℤ) - (l : ℤ)) * ((k : ℝ) * (2 : ℝ) ^ ((l : ℤ) - 2) / 2)
          = (k : ℝ) * ((2 : ℝ) ^ ((3 : ℤ) - (l : ℤ)) * ((2 : ℝ) ^ ((l : ℤ) - 2) / 2)) := by ring
        _ = (k : ℝ) * ((2 : ℝ) ^ ((3 : ℤ) - (l : ℤ)) * (2 : ℝ) ^ ((l : ℤ) - 3)) := by rw [hdiv2]
        _ = (k : ℝ) * (2 : ℝ) ^ (((3 : ℤ) - (l : ℤ)) + ((l : ℤ) - 3)) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        _ = (k : ℝ) := by simp
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ ((3 : ℤ) - (l : ℤ)) := by positivity
    calc (k : ℝ) * nuKL ν b' k l
        ≤ (k : ℝ) * ν (k * 2 ^ (l - 1)) := mul_le_mul_of_nonneg_left hnuKL_le hk_pos.le
      _ = (k : ℝ) * ν (2 * (k * 2 ^ (l - 2))) := by rw [h2a]
      _ = (2 : ℝ) ^ ((3 : ℤ) - (l : ℤ)) * (((k * 2 ^ (l - 2) : ℕ) : ℝ) / 2 * ν (2 * (k * 2 ^ (l - 2)))) := by
            rw [← hpow_rel, mul_assoc]
      _ ≤ (2 : ℝ) ^ ((3 : ℤ) - (l : ℤ)) * (nuBar ν (k * 2 ^ (l - 2)) - nuBar ν (2 * (k * 2 ^ (l - 2)))) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq h2pos
      _ = (2 : ℝ) ^ ((3 : ℤ) - (l : ℤ)) * (nuBar ν (k * 2 ^ (l - 2)) - nuBar ν (k * 2 ^ (l - 1))) ^ 2 := by
            rw [← h2a]
