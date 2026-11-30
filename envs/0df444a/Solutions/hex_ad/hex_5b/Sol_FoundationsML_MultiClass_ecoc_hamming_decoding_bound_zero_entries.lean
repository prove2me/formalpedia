-- Prove2me | solution 1 for FoundationsML.MultiClass.ecoc_hamming_decoding_bound_zero_entries
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:06:07.009621+00:00
-- url     : https://prove2.me/submissions/16693e33-a3c6-41d1-9a81-bde7582ab066

import Theorems.hex_00.hex_ec.Thm_FoundationsML_MultiClass_ecoc_hamming_decoding_training_error_bound

open FoundationsML.MultiClass

theorem solution {X Y : Type*} [DecidableEq Y] {m c : ℕ} (hm : 0 < m) (hc : 0 < c)
    (M : Y → Fin c → ℝ) (hM : ∀ r s, M r s = -1 ∨ M r s = 0 ∨ M r s = 1)
    (ρ : ℝ) (hρpos : 0 < ρ) (hρ : ∀ r r', r ≠ r' → ρ ≤ ∑ s, (1 - M r s * M r' s) / 2)
    (f : Fin c → X → ℝ) (h : X → Y)
    (hdec : ∀ x l, ∑ s, (1 - Real.sign (M (h x) s * f s x)) / 2 ≤
      ∑ s, (1 - Real.sign (M l s * f s x)) / 2)
    (x : Fin m → X) (y : Fin m → Y) :
    ((Finset.univ.filter fun i => h (x i) ≠ y i).card : ℝ) / m ≤
      ((c : ℝ) / ρ) * ((1 / ((m : ℝ) * c)) *
          ∑ i, ∑ s, (if M (y i) s = 0 then (1 : ℝ) else 0) +
        2 * ((1 / ((m : ℝ) * c)) *
          ∑ i, ∑ s, (if M (y i) s = 0 then (0 : ℝ) else
            if M (y i) s ≠ Real.sign (f s (x i)) then 1 else 0))) := by
  obtain ⟨h1, -⟩ := ecoc_hamming_decoding_training_error_bound hm M hM ρ hρpos hρ f h hdec x y
  refine le_trans h1 ?_
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hpt : ∀ i s, 1 - Real.sign (M (y i) s * f s (x i)) ≤
      (if M (y i) s = 0 then (1 : ℝ) else 0) +
        2 * (if M (y i) s = 0 then (0 : ℝ) else
          if M (y i) s ≠ Real.sign (f s (x i)) then 1 else 0) := by
    intro i s
    rcases hM (y i) s with h0 | h0 | h0 <;> rw [h0]
    · simp only [neg_mul, one_mul, Real.sign_neg, sub_neg_eq_add]
      norm_num
      rcases lt_trichotomy (f s (x i)) 0 with hf | hf | hf
      · rw [Real.sign_of_neg hf]; norm_num
      · rw [hf, Real.sign_zero]; norm_num
      · rw [Real.sign_of_pos hf]; norm_num
    · simp
    · simp only [one_mul]
      norm_num
      rcases lt_trichotomy (f s (x i)) 0 with hf | hf | hf
      · rw [Real.sign_of_neg hf]; norm_num
      · rw [hf, Real.sign_zero]; norm_num
      · rw [Real.sign_of_pos hf]; norm_num
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hpt i s
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hfac : ((c : ℝ) / ρ) * ((1 / ((m : ℝ) * c)) *
          ∑ i, ∑ s, (if M (y i) s = 0 then (1 : ℝ) else 0) +
        2 * ((1 / ((m : ℝ) * c)) *
          ∑ i, ∑ s, (if M (y i) s = 0 then (0 : ℝ) else
            if M (y i) s ≠ Real.sign (f s (x i)) then 1 else 0))) =
      1 / ((m : ℝ) * ρ) * (∑ i, ∑ s, (if M (y i) s = 0 then (1 : ℝ) else 0) +
        2 * ∑ i, ∑ s, (if M (y i) s = 0 then (0 : ℝ) else
            if M (y i) s ≠ Real.sign (f s (x i)) then 1 else 0)) := by
    field_simp
  rw [hfac]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)
