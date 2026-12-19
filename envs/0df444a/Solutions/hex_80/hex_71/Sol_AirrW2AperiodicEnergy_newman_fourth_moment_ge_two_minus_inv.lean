-- Prove2me | solution 1 for AirrW2AperiodicEnergy.newman_fourth_moment_ge_two_minus_inv
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T08:57:14.583087+00:00
-- url     : https://prove2.me/submissions/ef6cd403-d678-44f6-89a2-8a08939089e2

import Mathlib
import Definitions.hex_82.hex_79.Def_AirrW2AperiodicEnergy
set_option autoImplicit false
open AirrW2AperiodicEnergy

namespace AirrW2AperiodicEnergy.NI

theorem sumPrefix_eq {n : Nat} (f : Fin n → Int) : ∀ (m : Nat) (hm : m ≤ n),
    sumPrefix f m hm = ∑ i ∈ Finset.range m, (if h : i < n then f ⟨i, h⟩ else 0)
  | 0, _ => by simp [sumPrefix]
  | m + 1, hm => by
    rw [sumPrefix, sumPrefix_eq f m (Nat.le_of_succ_le hm), Finset.sum_range_succ]
    simp [show m < n from hm]

def g {n : Nat} (u : Fin n → Int) (i : Nat) : Int := if h : i < n then u ⟨i, h⟩ else 0

theorem g_ge {n : Nat} (u : Fin n → Int) (i : Nat) (h : n ≤ i) : g u i = 0 := by
  simp [g, Nat.not_lt.mpr h]

theorem wordWeight_eq {n : Nat} (u : Fin n → Int) :
    wordWeight u = ∑ i ∈ Finset.range n, g u i := by
  unfold wordWeight sumAll
  rw [sumPrefix_eq]; rfl

theorem autocorr_eq {n : Nat} (u : Fin n → Int) (k : Nat) :
    autocorr u k = ∑ i ∈ Finset.range n, g u i * g u (i + k) := by
  unfold autocorr sumAll
  rw [sumPrefix_eq]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < n := Finset.mem_range.mp hi
  by_cases h : i + k < n
  · simp [g, hi', h]
  · simp [g, hi', h]

theorem fourth_eq {n : Nat} (u : Fin n → Int) :
    fourthMoment u = autocorr u 0 * autocorr u 0 +
      2 * ∑ k ∈ Finset.range n, (if k = 0 then 0 else autocorr u k * autocorr u k) := by
  unfold fourthMoment sidelobeEnergy sumAll
  rw [sumPrefix_eq]
  congr 2
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < n := Finset.mem_range.mp hk
  simp [hk']

theorem sq_split (g : ℕ → ℤ) : ∀ N : ℕ,
    (∑ i ∈ Finset.range N, g i) * (∑ i ∈ Finset.range N, g i) =
      ∑ i ∈ Finset.range N, g i * g i + 2 * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range i, g j * g i
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ (fun i => ∑ j ∈ Finset.range i, g j * g i)]
    have := sq_split g N
    rw [← Finset.sum_mul]
    have h2 : ∑ x ∈ Finset.range N, g x * g N = (∑ x ∈ Finset.range N, g x) * g N := by
      rw [Finset.sum_mul]
    nlinarith [this, h2]

theorem pair_eq {n : Nat} (g : ℕ → ℤ) (hg : ∀ i, n ≤ i → g i = 0) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, g j * g i =
      ∑ k ∈ Finset.range n, (if k = 0 then 0 else ∑ i ∈ Finset.range n, g i * g (i + k)) := by
  rw [Finset.sum_comm' (t' := Finset.range n) (s' := fun j => Finset.Ico (j+1) n)]
  · have key : ∀ i ∈ Finset.range n, ∑ j ∈ Finset.Ico (i+1) n, g i * g j =
        ∑ k ∈ Finset.range n, (if k = 0 then 0 else g i * g (i + k)) := by
      intro i _
      have h1 : ∑ k ∈ Finset.range n, (if k = 0 then 0 else g i * g (i + k)) =
          ∑ k ∈ Finset.Ico 1 n, g i * g (i + k) := by
        have hsub : ∑ k ∈ Finset.Ico 1 n, (if k = 0 then 0 else g i * g (i + k)) =
            ∑ k ∈ Finset.range n, (if k = 0 then 0 else g i * g (i + k)) := by
          apply Finset.sum_subset
          · intro k hk; simp [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
          · intro k hk hk2
            have : k = 0 := by simp [Finset.mem_Ico, Finset.mem_range] at hk hk2 ⊢; omega
            simp [this]
        rw [← hsub]
        apply Finset.sum_congr rfl
        intro k hk
        have : k ≠ 0 := by simp [Finset.mem_Ico] at hk; omega
        simp [this]
      have h2 : ∑ k ∈ Finset.Ico 1 n, g i * g (i + k) = ∑ j ∈ Finset.Ico (1+i) (n+i), g i * g j := by
        rw [← Finset.sum_Ico_add' (fun j => g i * g j) 1 n i]
        apply Finset.sum_congr rfl; intro k _; rw [add_comm]
      rw [h1, h2]
      apply Finset.sum_subset
      · intro j hj; simp [Finset.mem_Ico] at hj ⊢; omega
      · intro j hj hj2
        have : n ≤ j := by simp [Finset.mem_Ico] at hj hj2 ⊢; omega
        simp [hg j this]
    have e1 : ∑ j ∈ Finset.range n, ∑ i ∈ Finset.Ico (j+1) n, g j * g i =
        ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, (if k = 0 then 0 else g i * g (i + k)) :=
      Finset.sum_congr rfl key
    have e2 : ∑ k ∈ Finset.range n, (if k = 0 then 0 else ∑ i ∈ Finset.range n, g i * g (i + k)) =
        ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range n, (if k = 0 then 0 else g i * g (i + k)) := by
      apply Finset.sum_congr rfl; intro k _
      by_cases h : k = 0 <;> simp [h]
    rw [e2, Finset.sum_comm (s := Finset.range n) (t := Finset.range n) (f := fun k i => if k = 0 then 0 else g i * g (i + k))]
    exact e1
  · intro x y
    simp only [Finset.mem_range, Finset.mem_Ico]
    omega

theorem main {n : Nat} (u : Fin n → Int)
    (hu : IsNewmanWord u) (hw : 2 ≤ wordWeight u) :
    wordWeight u * (2 * wordWeight u - 1) ≤ fourthMoment u := by
  have hg01 : ∀ i, g u i = 0 ∨ g u i = 1 := by
    intro i
    by_cases h : i < n
    · simpa [g, h] using hu ⟨i, h⟩
    · left; exact g_ge u i (by omega)
  have hg0 : ∀ i, 0 ≤ g u i := fun i => by rcases hg01 i with h | h <;> omega
  have hz : ∀ i, n ≤ i → g u i = 0 := fun i hi => g_ge u i hi
  have hC0 : autocorr u 0 = wordWeight u := by
    rw [autocorr_eq, wordWeight_eq]
    apply Finset.sum_congr rfl; intro i _
    rcases hg01 i with h | h <;> simp [h]
  have hCnn : ∀ k, 0 ≤ autocorr u k := by
    intro k; rw [autocorr_eq]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hg0 _) (hg0 _))
  have hsq := sq_split (g u) n
  have hpair := pair_eq (n := n) (g u) hz
  have hsum : ∑ i ∈ Finset.range n, g u i * g u i = wordWeight u := by
    rw [← hC0, autocorr_eq]; simp
  have hP : ∑ k ∈ Finset.range n, (if k = 0 then 0 else autocorr u k) ≤
      ∑ k ∈ Finset.range n, (if k = 0 then 0 else autocorr u k * autocorr u k) := by
    apply Finset.sum_le_sum; intro k _
    by_cases h : k = 0
    · simp [h]
    · simp only [h, if_false]
      have := hCnn k
      nlinarith [this, show (0:ℤ) ≤ autocorr u k * autocorr u k - autocorr u k from by
        by_cases h0 : autocorr u k = 0
        · simp [h0]
        · have : 1 ≤ autocorr u k := by omega
          nlinarith]
  have hQ : ∑ k ∈ Finset.range n, (if k = 0 then 0 else autocorr u k) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, g u j * g u i := by
    rw [hpair]
    apply Finset.sum_congr rfl; intro k _
    by_cases h : k = 0
    · simp [h]
    · simp only [h, if_false]; exact autocorr_eq u k
  rw [fourth_eq, hC0]
  rw [hsum, ← wordWeight_eq] at hsq
  nlinarith [hsq, hP, hQ]

end AirrW2AperiodicEnergy.NI

theorem solution {n : Nat} (u : Fin n → Int)
    (hu : AirrW2AperiodicEnergy.IsNewmanWord u) (hw : 2 ≤ AirrW2AperiodicEnergy.wordWeight u) :
    AirrW2AperiodicEnergy.wordWeight u * (2 * AirrW2AperiodicEnergy.wordWeight u - 1) ≤
      AirrW2AperiodicEnergy.fourthMoment u :=
  AirrW2AperiodicEnergy.NI.main u hu hw
