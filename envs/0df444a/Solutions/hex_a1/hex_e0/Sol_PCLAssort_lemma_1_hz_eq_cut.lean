-- Prove2me | solution 1 for PCLAssort.lemma_1_hz_eq_cut
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T23:06:46.722668+00:00
-- url     : https://prove2.me/submissions/4b63cdcf-f897-408d-89c1-97b0477efd8c

import Mathlib
import Definitions.hex_a0.hex_87.Def_PCLAssort_PCLInstance
import Definitions.hex_4a.hex_4f.Def_PCLAssort_hz
import Definitions.hex_28.hex_d1.Def_PCLAssort_cutValue
import Definitions.hex_96.hex_2f.Def_PCLAssort_pclEdges
import Definitions.hex_c0.hex_ed.Def_PCLAssort_pclWeight

open PCLAssort

lemma pcl_offDiag_sum {n : ℕ} (f : Fin n × Fin n → ℝ) :
    ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, f p =
      ∑ i, ∑ j, if i ≠ j then f (i, j) else 0 := by
  have h : (Finset.univ : Finset (Fin n)).offDiag =
      (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 ≠ p.2) := by
    ext p; simp
  rw [h, Finset.sum_filter, Finset.sum_product]

lemma pcl_term {n : ℕ} (I : PCLInstance n) (z : ℝ) (S : Finset (Fin n)) (i j : Fin n)
    (hij : i ≠ j) :
    nestWeight I S i j ^ I.γ i j * (nestRevenue I S i j - z) =
      (if i ∈ S ∧ j ∈ S then xiShare I z i j i + xiShare I z i j j else 0) +
      (if i ∈ S ∧ j ∉ S then I.v i * (I.r i - z) else 0) +
      (if j ∈ S ∧ i ∉ S then I.v j * (I.r j - z) else 0) := by
  have hγ := I.γ_pos i j hij
  have hγ0 : I.γ i j ≠ 0 := hγ.ne'
  have ha : 0 ≤ I.v i ^ (1 / I.γ i j) := Real.rpow_nonneg (I.v_nonneg i) _
  have hb : 0 ≤ I.v j ^ (1 / I.γ i j) := Real.rpow_nonneg (I.v_nonneg j) _
  have hpow : ∀ k, (I.v k ^ (1 / I.γ i j)) ^ I.γ i j = I.v k := fun k => by
    rw [one_div, Real.rpow_inv_rpow (I.v_nonneg k) hγ0]
  have hzero : ∀ k, I.v k ^ (1 / I.γ i j) = 0 → I.v k = 0 := fun k h => by
    rw [← hpow k, h, Real.zero_rpow hγ0]
  unfold nestRevenue xiShare
  unfold nestWeight
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp only [hi, hj, if_true, if_false,
    not_true, not_false_eq_true, and_true, and_false, mul_one, mul_zero,
    add_zero, zero_add]
  · set a := I.v i ^ (1 / I.γ i j)
    set b := I.v j ^ (1 / I.γ i j)
    rcases (add_nonneg ha hb).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow hγ0]
      have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      rw [ha0, hb0]; simp
    · rw [Real.rpow_sub hpos, Real.rpow_one]
      field_simp
      ring
  · rw [hpow]
    rcases ha.eq_or_lt with h0 | hpos
    · have := hzero i h0.symm; simp [this]
    · field_simp
  · rw [hpow]
    rcases hb.eq_or_lt with h0 | hpos
    · have := hzero j h0.symm; simp [this]
    · field_simp
  · rw [Real.zero_rpow hγ0, zero_mul]

lemma pcl_sym_sum {n : ℕ} (P Q : Fin n → Fin n → ℝ) (h : ∀ i j, P i j + P j i = Q i j + Q j i) :
    ∑ i, ∑ j, P i j = ∑ i, ∑ j, Q i j := by
  have hP : ∑ i, ∑ j, P j i = ∑ i, ∑ j, P i j := Finset.sum_comm
  have hQ : ∑ i, ∑ j, Q j i = ∑ i, ∑ j, Q i j := Finset.sum_comm
  have : ∑ i, ∑ j, (P i j + P j i) = ∑ i, ∑ j, (Q i j + Q j i) := by simp_rw [h]
  simp only [Finset.sum_add_distrib] at this
  linarith

theorem solution {n : ℕ} (I : PCLInstance n) (z : ℝ) (S : Finset (Fin n)) :
    hz I z S = cutValue (pclEdges n) (pclWeight I z) (S.image some) := by
  unfold cutValue pclEdges
  rw [Finset.filter_filter, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_option]
  simp only [Fintype.sum_option]
  simp [pclWeight]
  unfold hz
  rw [pcl_offDiag_sum]
  set g : Fin n → Fin n → ℝ := fun x k => xiShare I z x k x + xiShare I z k x x with hg
  trans ∑ i, ∑ j, if i ≠ j then (if i ∈ S then g i j else 0) +
      (if i ∈ S ∧ j ∉ S then 2 * (I.v i * (I.r i - z)) - xiShare I z i j i - xiShare I z j i i
        else 0) else 0
  · apply pcl_sym_sum
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [if_pos hij, if_pos hji, pcl_term I z S i j hij, pcl_term I z S j i hji, hg]
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj] <;> ring
  · refine Finset.sum_congr rfl fun x _ => ?_
    have hsplit : ∀ j, (if x ≠ j then (if x ∈ S then g x j else 0) +
        (if x ∈ S ∧ j ∉ S then 2 * (I.v x * (I.r x - z)) - xiShare I z x j x - xiShare I z j x x
          else 0) else 0) =
        (if x ≠ j then (if x ∈ S then g x j else 0) else 0) +
        (if ¬x = j ∧ x ∈ S ∧ j ∉ S then
          if x = j then 0 else 2 * (I.v x * (I.r x - z)) - xiShare I z x j x - xiShare I z j x x
        else 0) := by
      intro j; by_cases h : x = j <;> simp [h]
    rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_add_distrib]
    congr 1
    by_cases hx : x ∈ S
    · simp only [hx, if_true]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x), if_neg (not_not.mpr rfl), add_zero,
        ← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
      have : ∑ j ∈ Finset.univ.erase x, (if x ≠ j then g x j else 0) =
          ∑ j ∈ Finset.univ.erase x, g x j :=
        Finset.sum_congr rfl fun j hj => if_pos (Finset.ne_of_mem_erase hj).symm
      rw [this, hg]; ring
    · simp [hx]
