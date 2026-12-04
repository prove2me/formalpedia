-- Prove2me | solution 1 for ReLUSynth.Boolean.lemma_4_10
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T07:18:09.116293+00:00
-- url     : https://prove2.me/submissions/c7f7be54-022a-4692-a77e-08f4afe96aec

import Mathlib
import Definitions.hex_cf.hex_61.Def_ReLUSynth_Boolean_Calibrated

namespace RSAux

lemma geo (n : ℕ) : ∑ m ∈ Finset.range n, 2 ^ m + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

lemma geoFin (r : ℕ) : ∑ j : Fin r, 2 ^ (j : ℕ) + 1 = 2 ^ r := by
  rw [Fin.sum_univ_eq_sum_range (fun m => 2 ^ m) r]
  exact geo r

lemma geoLt (r : ℕ) (i : Fin r) :
    ∑ j : Fin r, (if j < i then 2 ^ (j : ℕ) else 0) + 1 = 2 ^ (i : ℕ) := by
  have e : ∀ j : Fin r, (if j < i then 2 ^ (j : ℕ) else 0) =
      (fun m : ℕ => if m < (i : ℕ) then 2 ^ m else 0) (j : ℕ) := by
    intro j
    simp only [Fin.lt_def]
  rw [Finset.sum_congr rfl (fun j _ => e j),
    Fin.sum_univ_eq_sum_range (fun m : ℕ => if m < (i : ℕ) then 2 ^ m else 0) r,
    ← Finset.sum_filter]
  have hf : (Finset.range r).filter (fun m => m < (i : ℕ)) = Finset.range (i : ℕ) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    have := i.isLt
    omega
  rw [hf]
  exact geo _

lemma bump (r : ℕ) (f g : Fin r → ℕ) (h : ∀ j, g j ≤ f j) (i : Fin r) :
    ∑ j, g j + f i ≤ ∑ j, f j + g i := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i)]
  have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ.erase i) => h j)
  omega

lemma modify (r : ℕ) (f : Fin r → ℕ) (a : Fin r) (v : ℕ) :
    ∑ j, (if j = a then v else f j) + f a = ∑ j, f j + v := by
  have h1 : ∑ j : Fin r, (if j = a then f a else 0) = f a := by simp
  have h2 : ∑ j : Fin r, (if j = a then v else 0) = v := by simp
  have h3 : ∑ j, ((if j = a then v else f j) + (if j = a then f a else 0)) =
      ∑ j, (f j + (if j = a then v else 0)) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = a
    · subst h
      simp only [if_true]
      exact add_comm _ _
    · simp only [if_neg h, add_zero]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2] at h3
  exact h3

lemma main (r : ℕ) (k : Fin r → ℕ) (hr : 2 ≤ r) (hk : ∀ i, 3 ≤ k i)
    (ω : (i : Fin r) → Fin (k i) → ℕ)
    (hsame : ∀ y : (i : Fin r) → Fin (k i) → Bool,
      (2 ^ r - 1 ≤ ∑ i, ∑ γ, ω i γ * (if y i γ then 1 else 0)) ↔
        (2 ^ r - 1 ≤ ∑ i, ∑ γ, 2 ^ i.val * (if y i γ then 1 else 0))) :
    ∀ i γ, ω i γ = 2 ^ i.val := by
  classical
  have hP : ∀ s : (j : Fin r) → Finset (Fin (k j)),
      (2 ^ r - 1 ≤ ∑ j, ∑ γ ∈ s j, ω j γ) ↔
        (2 ^ r - 1 ≤ ∑ j : Fin r, (s j).card * 2 ^ (j : ℕ)) := by
    intro s
    have h := hsame (fun j γ => decide (γ ∈ s j))
    have e1 : ∑ i, ∑ γ, ω i γ * (if decide (γ ∈ s i) = true then 1 else 0) =
        ∑ j, ∑ γ ∈ s j, ω j γ := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [decide_eq_true_eq, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have e2 : ∑ i : Fin r, ∑ γ : Fin (k i),
        2 ^ i.val * (if decide (γ ∈ s i) = true then 1 else 0) =
        ∑ j : Fin r, (s j).card * 2 ^ (j : ℕ) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [decide_eq_true_eq, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
    rw [← e1, ← e2]
    exact h
  have hM : ∑ j : Fin r, 2 ^ (j : ℕ) + 1 = 2 ^ r := geoFin r
  have hA : ∀ c : (j : Fin r) → Fin (k j), ∑ j : Fin r, 2 ^ (j : ℕ) ≤ ∑ j, ω j (c j) := by
    intro c
    have h := (hP (fun j => {c j})).mpr (by
      simp only [Finset.card_singleton, one_mul]
      omega)
    simp only [Finset.sum_singleton] at h
    omega
  have hB : ∀ (i : Fin r) (c c' : (j : Fin r) → Fin (k j)), (∀ j, c j ≠ c' j) →
      ∑ j, ω j (c j) + ∑ j, (if j < i then ω j (c' j) else 0) + 1 ≤
        ∑ j : Fin r, 2 ^ (j : ℕ) + ω i (c i) := by
    intro i c c' hne
    have h := hP (fun j => if j < i then {c j, c' j} else if j = i then ∅ else {c j})
    have t1 : ∀ j, ∑ γ ∈ (if j < i then {c j, c' j} else
        if j = i then (∅ : Finset (Fin (k j))) else {c j}), ω j γ +
          (if j = i then ω i (c i) else 0) =
        ω j (c j) + (if j < i then ω j (c' j) else 0) := by
      intro j
      by_cases h1 : j < i
      · simp [h1, ne_of_lt h1, Finset.sum_pair (hne j)]
      · by_cases h2 : j = i
        · subst h2
          simp
        · simp [h1, h2]
    have t2 : ∀ j, (if j < i then ({c j, c' j} : Finset (Fin (k j))) else
        if j = i then ∅ else {c j}).card * 2 ^ (j : ℕ) + (if j = i then 2 ^ (i : ℕ) else 0) =
        2 ^ (j : ℕ) + (if j < i then 2 ^ (j : ℕ) else 0) := by
      intro j
      by_cases h1 : j < i
      · simp [h1, ne_of_lt h1, Finset.card_pair (hne j)]
        ring
      · by_cases h2 : j = i
        · subst h2
          simp
        · simp [h1, h2]
    have z1 : ∑ j : Fin r, (if j = i then ω i (c i) else 0) = ω i (c i) := by simp
    have z2 : ∑ j : Fin r, (if j = i then 2 ^ (i : ℕ) else 0) = 2 ^ (i : ℕ) := by simp
    have s1 := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin r))) rfl (fun j _ => t1 j)
    have s2 := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin r))) rfl (fun j _ => t2 j)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, z1] at s1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, z2] at s2
    have h4 := geoLt r i
    have h5 : ¬ (2 ^ r - 1 ≤ ∑ j : Fin r, (if j < i then ({c j, c' j} : Finset (Fin (k j))) else
        if j = i then ∅ else {c j}).card * 2 ^ (j : ℕ)) := by omega
    have h6 := fun hh => h5 (h.mp hh)
    omega
  have hc' : ∀ c : (j : Fin r) → Fin (k j), ∃ c' : (j : Fin r) → Fin (k j), ∀ j, c j ≠ c' j := by
    intro c
    refine ⟨fun j => if (c j).val = 0 then ⟨1, by have := hk j; omega⟩
      else ⟨0, by have := hk j; omega⟩, fun j => ?_⟩
    beta_reduce
    by_cases h : (c j).val = 0
    · rw [if_pos h]
      intro e
      rw [e] at h
      exact Nat.one_ne_zero h
    · rw [if_neg h]
      intro e
      exact h (by rw [e])
  obtain ⟨c0⟩ : Nonempty ((j : Fin r) → Fin (k j)) :=
    ⟨fun j => ⟨0, by have := hk j; omega⟩⟩
  have hlow : ∀ n : ℕ, ∀ i : Fin r, i.val = n → ∀ γ, 2 ^ (i : ℕ) ≤ ω i γ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi γ
      obtain ⟨c', hc⟩ := hc' (Function.update c0 i γ)
      have h1 := hB i (Function.update c0 i γ) c' hc
      rw [Function.update_self] at h1
      have h2 := hA (Function.update c0 i γ)
      have h3 : ∑ j : Fin r, (if j < i then 2 ^ (j : ℕ) else 0) ≤
          ∑ j, (if j < i then ω j (c' j) else 0) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j < i
        · rw [if_pos hj, if_pos hj]
          exact ih j.val (by rw [← hi]; exact hj) j rfl (c' j)
        · rw [if_neg hj, if_neg hj]
      have h4 := geoLt r i
      omega
  have hlow' : ∀ (i : Fin r) (γ : Fin (k i)), 2 ^ (i : ℕ) ≤ ω i γ := fun i γ => hlow i.val i rfl γ
  intro i γ
  apply le_antisymm _ (hlow' i γ)
  obtain ⟨i', hne⟩ : ∃ i' : Fin r, i' ≠ i := by
    by_cases h0 : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at h0; exact Nat.one_ne_zero h0⟩
    · exact ⟨⟨0, by omega⟩, fun e => h0 (by rw [← e])⟩
  obtain ⟨c', hc⟩ := hc' (Function.update c0 i γ)
  have h1 := hB i' (Function.update c0 i γ) c' hc
  have h3 : ∑ j : Fin r, (if j < i' then 2 ^ (j : ℕ) else 0) ≤
      ∑ j, (if j < i' then ω j (c' j) else 0) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j < i'
    · rw [if_pos hj, if_pos hj]
      exact hlow' j (c' j)
    · rw [if_neg hj, if_neg hj]
  have h4 := geoLt r i'
  have h5 := modify r (fun j => ω j (Function.update c0 i γ j)) i' (2 ^ (i' : ℕ))
  have h6 := bump r (fun j => if j = i' then 2 ^ (i' : ℕ) else ω j (Function.update c0 i γ j))
    (fun j => 2 ^ (j : ℕ)) (by
      intro j
      by_cases h : j = i'
      · rw [if_pos h, h]
      · rw [if_neg h]
        exact hlow' j _) i
  beta_reduce at h5 h6
  rw [if_neg (Ne.symm hne), Function.update_self] at h6
  omega

end RSAux

open ReLUSynth.Boolean

theorem solution (r : ℕ) (k : Fin r → ℕ) (hr : 2 ≤ r) (hk : ∀ i, 3 ≤ k i)
    (ω : (i : Fin r) → Fin (k i) → ℕ) (hpos : ∀ i γ, 0 < ω i γ)
    (hsame : ∀ y : (i : Fin r) → Fin (k i) → Bool,
      (2 ^ r - 1 ≤ ∑ i, ∑ γ, ω i γ * (if y i γ then 1 else 0)) ↔
        (2 ^ r - 1 ≤ ∑ i, ∑ γ, 2 ^ i.val * (if y i γ then 1 else 0))) :
    ∀ i γ, ω i γ = 2 ^ i.val := by
  exact RSAux.main r k hr hk ω hsame
