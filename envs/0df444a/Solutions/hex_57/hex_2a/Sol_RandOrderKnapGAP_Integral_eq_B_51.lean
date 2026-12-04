-- Prove2me | solution 1 for RandOrderKnapGAP.Integral.eq_B_51
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T17:09:21.44361+00:00
-- url     : https://prove2.me/submissions/bf8b7ee5-4e6e-42c9-a2a4-be888a52307c

import Mathlib
import Definitions.hex_78.hex_3c.Def_RandOrderKnapGAP_Integral_Constants

open scoped BigOperators
open Finset

namespace RandOrderKnapGAP.Integral.Sol51

lemma sumsq_le_Jbound {ι : Type*} (s : Finset ι) (a : ι → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ δ) :
    ∑ i ∈ s, a i ^ 2 ≤ Jbound δ (∑ i ∈ s, a i) := by
  classical
  set C := ∑ i ∈ s, a i with hC
  set m : ℝ := ((⌊C / δ⌋ : ℤ) : ℝ) with hm
  set r := C - m * δ with hr
  have hfl : m ≤ C / δ := Int.floor_le _
  have hfl2 : C / δ < m + 1 := Int.lt_floor_add_one _
  have hr0 : 0 ≤ r := by
    have := (le_div_iff₀ hδ).1 hfl; linarith
  have hrδ : r < δ := by
    have := (div_lt_iff₀ hδ).1 hfl2; nlinarith
  have key : ∀ i ∈ s, a i ^ 2 ≤ r * a i + δ * max (a i - r) 0 := by
    intro i hi
    have := h0 i hi; have := h1 i hi
    rcases le_total (a i) r with h | h
    · rw [max_eq_right (by linarith)]; nlinarith
    · rw [max_eq_left (by linarith)]; nlinarith
  set K := s.filter (fun i => r < a i)
  have hmax : ∑ i ∈ s, max (a i - r) 0 = ∑ i ∈ K, (a i - r) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · exact max_eq_left (by linarith)
    · exact max_eq_right (by linarith)
  have hK1 : ∑ i ∈ K, (a i - r) ≤ (K.card : ℝ) * (δ - r) := by
    have := Finset.sum_le_sum (s := K) (f := fun i => a i - r) (g := fun _ => δ - r)
      (fun i hi => by have := h1 i (Finset.mem_filter.1 hi).1; linarith)
    rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
  have hK2 : ∑ i ∈ K, (a i - r) ≤ C - (K.card : ℝ) * r := by
    rw [Finset.sum_sub_distrib]
    have : ∑ i ∈ K, a i ≤ C := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i hi _ => h0 i hi)
    simp; linarith
  have hbound : ∑ i ∈ K, (a i - r) ≤ m * (δ - r) := by
    rcases le_or_gt (K.card : ℤ) ⌊C / δ⌋ with h | h
    · have : (K.card : ℝ) ≤ m := by rw [hm]; exact_mod_cast h
      nlinarith
    · have : m + 1 ≤ (K.card : ℝ) := by
        rw [hm]; exact_mod_cast (Int.add_one_le_iff.2 h)
      nlinarith
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hmax] at hsum
  have hδb : δ * ∑ i ∈ K, (a i - r) ≤ δ * (m * (δ - r)) :=
    mul_le_mul_of_nonneg_left hbound hδ.le
  have hJ : Jbound δ C = m * δ ^ 2 + r ^ 2 := rfl
  rw [hJ]
  nlinarith

lemma filter_empty_of_lt {L k : ℕ} (s : Finset (Fin L)) (hk : k < s.card) :
    (univ.powersetCard k).filter (fun S : Finset (Fin L) => s ⊆ S) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro S hS hsS
  have := Finset.card_le_card hsS
  rw [(Finset.mem_powersetCard.1 hS).2] at this
  omega

lemma cnt1 (L k : ℕ) (hk : k ≤ L) (j : Fin L) :
    (((univ.powersetCard k).filter (fun S : Finset (Fin L) => j ∈ S)).card : ℝ) * L
      = k * (L.choose k : ℝ) := by
  have hf : (univ.powersetCard k).filter (fun S : Finset (Fin L) => j ∈ S)
      = (univ.powersetCard k).filter (fun S => {j} ⊆ S) := by simp
  rw [hf]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [filter_empty_of_lt _ (by simp)]; simp
  rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) (by simp; omega)]
  simp only [card_singleton, card_univ, Fintype.card_fin]
  have := Nat.choose_mul (n := L) (k := k) (s := 1) hk0
  simp only [Nat.choose_one_right] at this
  have h' : ((L.choose k * k : ℕ) : ℝ) = ((L * (L - 1).choose (k - 1) : ℕ) : ℝ) := by
    rw [this]
  push_cast at h'
  linarith

lemma cnt2 (L k : ℕ) (hk : k ≤ L) (j j' : Fin L) (hjj : j ≠ j') :
    (((univ.powersetCard k).filter (fun S : Finset (Fin L) => j ∈ S ∧ j' ∈ S)).card : ℝ)
      * ((L : ℝ) * ((L : ℝ) - 1)) = k * ((k : ℝ) - 1) * (L.choose k : ℝ) := by
  have hf : (univ.powersetCard k).filter (fun S : Finset (Fin L) => j ∈ S ∧ j' ∈ S)
      = (univ.powersetCard k).filter (fun S => {j, j'} ⊆ S) := by
    ext S; simp [Finset.insert_subset_iff]
  have hc2 : ({j, j'} : Finset (Fin L)).card = 2 := Finset.card_pair hjj
  rw [hf]
  rcases lt_or_ge k 2 with hk2 | hk2
  · rw [filter_empty_of_lt _ (by omega)]
    interval_cases k <;> simp
  rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) (by omega), hc2]
  simp only [card_univ, Fintype.card_fin]
  have := Nat.choose_mul (n := L) (k := k) (s := 2) hk2
  have h' : ((L.choose k * k.choose 2 : ℕ) : ℝ) = ((L.choose 2 * (L - 2).choose (k - 2) : ℕ) : ℝ) := by
    rw [this]
  push_cast at h'
  rw [Nat.cast_choose_two, Nat.cast_choose_two] at h'
  linear_combination (-2 : ℝ) * h'

lemma sum_mem_eq {L : ℕ} (S : Finset (Fin L)) (f : Fin L → ℝ) :
    ∑ j ∈ S, f j = ∑ j, if j ∈ S then f j else 0 := by
  rw [← Finset.sum_filter]; congr 1; ext; simp

end RandOrderKnapGAP.Integral.Sol51

open RandOrderKnapGAP.Integral in
theorem solution (L k' : ℕ) (hL : 2 ≤ L) (hk : k' ≤ L) (c : Fin L → ℝ) (hc : ∀ j, 0 ≤ c j) :
    let τ : ℝ := (k' : ℝ) / (L : ℝ)
    let C₀ : ℝ := ∑ j, c j
    let J₀ : ℝ := ∑ j, c j ^ 2
    let subsets : Finset (Finset (Fin L)) := Finset.univ.powersetCard k'
    let M : ℝ := (Nat.choose L k' : ℝ)
    let Y : Finset (Fin L) → ℝ := fun S => ∑ j ∈ S, c j
    (∀ j, ((subsets.filter (fun S => j ∈ S)).card : ℝ) / M = τ) ∧
    (∀ j j', j ≠ j' → ((subsets.filter (fun S => j ∈ S ∧ j' ∈ S)).card : ℝ) / M
        = (k' : ℝ) * ((k' : ℝ) - 1) / ((L : ℝ) * ((L : ℝ) - 1))) ∧
    (∑ S ∈ subsets, Y S) / M = τ * C₀ ∧
    (∑ S ∈ subsets, Y S ^ 2) / M
        = τ ^ 2 * C₀ ^ 2 + τ * (1 - τ) * J₀ - τ * (1 - τ) / ((L : ℝ) - 1) * (C₀ ^ 2 - J₀) ∧
    (∀ δ : ℝ, 0 < δ → (∀ j, c j ≤ δ) →
      (∑ S ∈ subsets, Y S ^ 2) / M ≤ τ ^ 2 * C₀ ^ 2 + τ * (1 - τ) * Jbound δ C₀) := by
  intro τ C₀ J₀ subsets M Y
  have hM : (0:ℝ) < M := Nat.cast_pos.2 (Nat.choose_pos hk)
  have hL2 : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0:ℝ) < L := by linarith
  have hL1 : (0:ℝ) < (L:ℝ) - 1 := by linarith
  set q : ℝ := (k' : ℝ) * ((k' : ℝ) - 1) / ((L : ℝ) * ((L : ℝ) - 1)) with hq
  have h1 : ∀ j, ((subsets.filter (fun S => j ∈ S)).card : ℝ) = τ * M := by
    intro j
    have := Sol51.cnt1 L k' hk j
    simp only [τ, M, subsets]
    field_simp
    linarith
  have h2 : ∀ j j', j ≠ j' →
      ((subsets.filter (fun S => j ∈ S ∧ j' ∈ S)).card : ℝ) = q * M := by
    intro j j' hjj
    have := Sol51.cnt2 L k' hk j j' hjj
    simp only [hq, M, subsets]
    rw [eq_div_iff (by positivity)] at *
    field_simp
    linarith
  have hs1 : ∑ S ∈ subsets, Y S = ∑ j, c j * τ * M := by
    simp only [Y]
    simp_rw [Sol51.sum_mem_eq _ c]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, h1 j]; ring
  have hs2 : ∑ S ∈ subsets, Y S ^ 2
      = ∑ j, ∑ j', c j * c j' * (if j = j' then τ * M else q * M) := by
    have e : ∀ S : Finset (Fin L), Y S ^ 2
        = ∑ j, ∑ j', if j ∈ S ∧ j' ∈ S then c j * c j' else 0 := by
      intro S
      simp only [Y, sq, Finset.sum_mul_sum]
      rw [Sol51.sum_mem_eq S]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Sol51.sum_mem_eq S]
      split_ifs with hj
      · refine Finset.sum_congr rfl fun j' _ => ?_
        by_cases hj' : j' ∈ S <;> simp [hj, hj']
      · simp [hj]
    simp_rw [e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    split_ifs with hjj
    · subst hjj; simp only [and_self, h1]; ring
    · rw [h2 j j' hjj]; ring
  have hs2' : ∑ S ∈ subsets, Y S ^ 2 = M * (q * C₀ ^ 2 + (τ - q) * J₀) := by
    rw [hs2]
    have inner : ∀ j, ∑ j', c j * c j' * (if j = j' then τ * M else q * M)
        = M * q * C₀ * c j + M * (τ - q) * c j ^ 2 := by
      intro j
      have e : ∀ j', c j * c j' * (if j = j' then τ * M else q * M)
          = M * q * c j * c j' + (if j = j' then M * (τ - q) * c j ^ 2 else 0) := by
        intro j'
        by_cases h : j = j'
        · subst h; simp only [if_true]; ring
        · simp only [h, if_false]; ring
      rw [Finset.sum_congr rfl (fun j' _ => e j'), Finset.sum_add_distrib, Finset.sum_ite_eq,
        if_pos (mem_univ _), ← Finset.mul_sum]
      simp only [C₀]; ring
    rw [Finset.sum_congr rfl (fun j _ => inner j), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    simp only [C₀, J₀]; ring
  have hE2 : (∑ S ∈ subsets, Y S ^ 2) / M
      = τ ^ 2 * C₀ ^ 2 + τ * (1 - τ) * J₀ - τ * (1 - τ) / ((L : ℝ) - 1) * (C₀ ^ 2 - J₀) := by
    rw [hs2']
    simp only [τ, hq]
    field_simp
    ring
  refine ⟨fun j => by rw [h1 j]; field_simp, fun j j' hjj => by rw [h2 j j' hjj]; field_simp,
    ?_, hE2, ?_⟩
  · rw [hs1, ← Finset.sum_mul, ← Finset.sum_mul, mul_div_assoc, div_self hM.ne', mul_one,
      mul_comm]
  · intro δ hδ hcδ
    rw [hE2]
    have hJ : J₀ ≤ Jbound δ C₀ :=
      Sol51.sumsq_le_Jbound _ c δ hδ (fun j _ => hc j) (fun j _ => hcδ j)
    have hCJ : J₀ ≤ C₀ ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => hc j)
    have hτ0 : 0 ≤ τ := by positivity
    have hτ1 : τ ≤ 1 := by
      simp only [τ]; rw [div_le_one hL0]; exact_mod_cast hk
    have ht : 0 ≤ τ * (1 - τ) := mul_nonneg hτ0 (by linarith)
    have ht2 : 0 ≤ τ * (1 - τ) / ((L : ℝ) - 1) * (C₀ ^ 2 - J₀) :=
      mul_nonneg (div_nonneg ht hL1.le) (by linarith)
    nlinarith
