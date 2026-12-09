-- Prove2me | solution 1 for PerishableInventory.fifo_expiry_eq_packing
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-11-25T02:27:56.710796+00:00
-- url     : https://prove2.me/submissions/e594a23b-04c9-4da3-b428-b808f1392758

import Mathlib
import Definitions.hex_90.hex_e1.Def_perishable_inventory_dynamics
import Theorems.hex_eb.hex_25.Thm_PerishableInventory_packing_recursion

open PerishableInventory

namespace FifoExpiryAux

lemma postOrder_nonneg {m : ℕ} {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k) (r : ℝ) (k : ℕ) :
    0 ≤ postOrder m x r k := by
  by_cases hk : k = m - 1
  · simp only [postOrder, if_pos hk]
    exact add_nonneg (hx k) (le_max_left _ _)
  · simp only [postOrder, if_neg hk]
    exact hx k

lemma leftover_nonneg {v : ℕ → ℝ} (hv : ∀ k, 0 ≤ v k) (dd : ℝ) (k : ℕ) :
    0 ≤ leftover v dd k :=
  le_min (hv k) (le_max_left _ _)

lemma preInv_nonneg (m : ℕ) (d y : ℕ → ℝ) : ∀ t k, 0 ≤ preInv m d y t k := by
  intro t
  induction t with
  | zero => intro k; simp [preInv]
  | succ t ih =>
    intro k
    by_cases hk : k + 1 < m
    · simp only [preInv, ageStock, if_pos hk]
      exact leftover_nonneg (postOrder_nonneg ih _) _ _
    · simp only [preInv, ageStock, if_neg hk]
      exact le_refl 0

lemma postInv_nonneg (m : ℕ) (d y : ℕ → ℝ) (t k : ℕ) : 0 ≤ postInv m d y t k :=
  postOrder_nonneg (preInv_nonneg m d y t) _ _

lemma expiry_nonneg (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : 0 ≤ expiry m d y t :=
  leftover_nonneg (postInv_nonneg m d y t) _ _

lemma sum_leftover {v : ℕ → ℝ} (hv : ∀ k, 0 ≤ v k) {dd : ℝ} (hdd : 0 ≤ dd) :
    ∀ k, ∑ j ∈ Finset.range (k + 1), leftover v dd j =
      max 0 (∑ j ∈ Finset.range (k + 1), v j - dd) := by
  intro k
  induction k with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, leftover]
    exact min_eq_right (max_le (hv 0) (by linarith))
  | succ k ih =>
    have e : ∑ j ∈ Finset.range (k + 1 + 1), v j =
        ∑ j ∈ Finset.range (k + 1), v j + v (k + 1) := Finset.sum_range_succ _ _
    rw [Finset.sum_range_succ, ih]
    simp only [leftover]
    rw [e]
    set A := ∑ j ∈ Finset.range (k + 1), v j - dd with hA'
    have hv1 := hv (k + 1)
    have e2 : ∑ j ∈ Finset.range (k + 1), v j + v (k + 1) - dd = A + v (k + 1) := by
      rw [hA']; ring
    rw [e2]
    rcases le_total 0 A with hA | hA
    · rw [max_eq_right hA, max_eq_right (by linarith : (0 : ℝ) ≤ A + v (k + 1)),
        min_eq_left (by linarith)]
    · rw [max_eq_left hA]
      rcases le_total 0 (A + v (k + 1)) with hB | hB
      · rw [max_eq_right hB, min_eq_right (by linarith)]
        ring
      · rw [max_eq_left hB, min_eq_right hv1, add_zero]

lemma preInv_top (m : ℕ) (d y : ℕ → ℝ) : ∀ t k, m - 1 ≤ k → preInv m d y t k = 0 := by
  intro t
  cases t with
  | zero => intro k _; simp [preInv]
  | succ t =>
    intro k hk
    have : ¬ (k + 1 < m) := by omega
    simp only [preInv, ageStock, if_neg this]

lemma postInv_of_ne (m : ℕ) (d y : ℕ → ℝ) (t k : ℕ) (hk : k ≠ m - 1) :
    postInv m d y t k = preInv m d y t k := by
  simp only [postInv, postOrder, if_neg hk]

lemma preInv_succ (m : ℕ) (d y : ℕ → ℝ) (t k : ℕ) (hk : k + 1 < m) :
    preInv m d y (t + 1) k = leftover (postInv m d y t) (d t) (k + 1) := by
  simp only [preInv, ageStock, if_pos hk, postInv]

lemma preInv_early (m : ℕ) (d y : ℕ → ℝ) :
    ∀ t k, k + t + 1 < m → preInv m d y t k = 0 := by
  intro t
  induction t with
  | zero => intro k _; simp [preInv]
  | succ t ih =>
    intro k hk
    rw [preInv_succ m d y t k (by omega)]
    have h1 : postInv m d y t (k + 1) = 0 := by
      rw [postInv_of_ne m d y t (k + 1) (by omega)]
      exact ih (k + 1) (by omega)
    simp only [leftover, h1]
    exact min_eq_left (le_max_left _ _)

lemma sum_postInv (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (t : ℕ) :
    ∑ j ∈ Finset.range m, postInv m d y t j =
      max (∑ j ∈ Finset.range m, preInv m d y t j) (y t) := by
  have h1 : ∀ j, postInv m d y t j = preInv m d y t j +
      (if j = m - 1 then max 0 (y t - ∑ i ∈ Finset.range m, preInv m d y t i) else 0) := by
    intro j
    by_cases hj : j = m - 1
    · simp only [postInv, postOrder, if_pos hj]
    · simp only [postInv, postOrder, if_neg hj, add_zero]
  simp only [h1, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' (Finset.range m) (m - 1)]
  rw [if_pos (Finset.mem_range.2 (by omega))]
  set I := ∑ j ∈ Finset.range m, preInv m d y t j
  rcases le_total I (y t) with h | h
  · rw [max_eq_right (by linarith : (0 : ℝ) ≤ y t - I), max_eq_right h]
    ring
  · rw [max_eq_left (by linarith : y t - I ≤ 0), max_eq_left h, add_zero]

noncomputable def Q (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.range t, expiry m d y s

noncomputable def S (m : ℕ) (d y : ℕ → ℝ) (t g : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (g + 1), postInv m d y t j

noncomputable def V (m : ℕ) (d y : ℕ → ℝ) (t g : ℕ) : ℝ := Q m d y t + S m d y t g

lemma Q_mono (m : ℕ) (d y : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) : Q m d y a ≤ Q m d y b := by
  unfold Q
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
  intro i _ _
  exact expiry_nonneg m d y i

lemma add_max_zero (q x : ℝ) : q + max 0 x = max q (q + x) := by
  rw [← max_add_add_left, add_zero]

lemma expiry_eq (m : ℕ) (d y : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (t : ℕ) :
    expiry m d y t = max 0 (postInv m d y t 0 - d t) := by
  have h := sum_leftover (postInv_nonneg m d y t) (hd t) 0
  simp only [zero_add, Finset.sum_range_one] at h
  exact h

lemma step_zero (m : ℕ) (d y : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (t : ℕ) :
    Q m d y (t + 1) = max (Q m d y t) (V m d y t 0 - d t) := by
  unfold V S Q
  rw [Finset.sum_range_succ, expiry_eq m d y hd t, zero_add, Finset.sum_range_one, add_max_zero]
  congr 1
  ring

lemma step_succ (m : ℕ) (d y : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (t g : ℕ) (hg : g + 1 < m) :
    V m d y (t + 1) g = max (Q m d y t) (V m d y t (g + 1) - d t) := by
  have hS : S m d y (t + 1) g =
      ∑ j ∈ Finset.range (g + 1), leftover (postInv m d y t) (d t) (j + 1) := by
    unfold S
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [postInv_of_ne m d y (t + 1) j (by omega), preInv_succ m d y t j (by omega)]
  have hsum := sum_leftover (postInv_nonneg m d y t) (hd t) (g + 1)
  rw [Finset.sum_range_succ'] at hsum
  have hE : expiry m d y t = leftover (postInv m d y t) (d t) 0 := rfl
  have hQ : Q m d y (t + 1) = Q m d y t + expiry m d y t := by
    unfold Q; rw [Finset.sum_range_succ]
  have hL : ∑ j ∈ Finset.range (g + 1), leftover (postInv m d y t) (d t) (j + 1) =
      max 0 (S m d y t (g + 1) - d t) - expiry m d y t := by
    rw [hE]; unfold S; linarith
  unfold V
  rw [hQ, hS, hL]
  have e : Q m d y t + expiry m d y t + (max 0 (S m d y t (g + 1) - d t) - expiry m d y t) =
      Q m d y t + max 0 (S m d y t (g + 1) - d t) := by ring
  rw [e, add_max_zero]
  congr 1
  ring

lemma V_top (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (t : ℕ) :
    V m d y t (m - 1) =
      max (Q m d y t + ∑ j ∈ Finset.range m, preInv m d y t j) (Q m d y t + y t) := by
  unfold V S
  rw [show m - 1 + 1 = m by omega, sum_postInv m hm d y t, max_add_add_left]

lemma I_eq_S (m : ℕ) (hm : 2 ≤ m) (d y : ℕ → ℝ) (t : ℕ) :
    ∑ j ∈ Finset.range m, preInv m d y t j = S m d y t (m - 2) := by
  unfold S
  rw [show m - 2 + 1 = m - 1 by omega]
  have e : ∑ j ∈ Finset.range m, preInv m d y t j =
      ∑ j ∈ Finset.range (m - 1), preInv m d y t j + preInv m d y t (m - 1) := by
    rw [← Finset.sum_range_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  rw [e, preInv_top m d y t (m - 1) (le_refl _), add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.1 hj
  rw [postInv_of_ne m d y t j (by omega)]

lemma I_eq_zero (m : ℕ) (hm : m = 1) (d y : ℕ → ℝ) (t : ℕ) :
    ∑ j ∈ Finset.range m, preInv m d y t j = 0 := by
  subst hm
  simp only [Finset.sum_range_one]
  exact preInv_top 1 d y t 0 (le_refl _)

lemma lower (m : ℕ) (d y : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) :
    ∀ g, g + 1 ≤ m → ∀ t,
      V m d y t g - ∑ j ∈ Finset.range (g + 1), d (t + j) ≤ Q m d y (t + g + 1) := by
  intro g
  induction g with
  | zero =>
    intro _ t
    simp only [add_zero, zero_add, Finset.sum_range_one]
    rw [step_zero m d y hd t]
    exact le_max_right _ _
  | succ g ih =>
    intro hg t
    have h1 := step_succ m d y hd t g (by omega)
    have h2 := ih (by omega) (t + 1)
    have h3 : V m d y t (g + 1) - d t ≤ V m d y (t + 1) g := by rw [h1]; exact le_max_right _ _
    have hs1 : ∑ j ∈ Finset.range (g + 1 + 1), d (t + j) =
        ∑ j ∈ Finset.range (g + 1), d (t + (j + 1)) + d (t + 0) := Finset.sum_range_succ' _ _
    have hs2 : ∑ j ∈ Finset.range (g + 1), d (t + 1 + j) =
        ∑ j ∈ Finset.range (g + 1), d (t + (j + 1)) :=
      Finset.sum_congr rfl (fun j _ => by rw [show t + 1 + j = t + (j + 1) by omega])
    have hd0 : d (t + 0) = d t := by rw [add_zero]
    have e1 : t + (g + 1) + 1 = t + 1 + g + 1 := by omega
    rw [hs1, e1]
    linarith

lemma upper (m : ℕ) (d y : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) :
    ∀ g, g + 1 ≤ m → ∀ t,
      Q m d y (t + g + 1) ≤
        max (Q m d y (t + g)) (V m d y t g - ∑ j ∈ Finset.range (g + 1), d (t + j)) := by
  intro g
  induction g with
  | zero =>
    intro _ t
    simp only [add_zero, zero_add, Finset.sum_range_one]
    rw [step_zero m d y hd t]
  | succ g ih =>
    intro hg t
    have h1 := step_succ m d y hd t g (by omega)
    have h2 := ih (by omega) (t + 1)
    have hs1 : ∑ j ∈ Finset.range (g + 1 + 1), d (t + j) =
        ∑ j ∈ Finset.range (g + 1), d (t + (j + 1)) + d (t + 0) := Finset.sum_range_succ' _ _
    have hs2 : ∑ j ∈ Finset.range (g + 1), d (t + 1 + j) =
        ∑ j ∈ Finset.range (g + 1), d (t + (j + 1)) :=
      Finset.sum_congr rfl (fun j _ => by rw [show t + 1 + j = t + (j + 1) by omega])
    have hd0 : d (t + 0) = d t := by rw [add_zero]
    have hX : 0 ≤ ∑ j ∈ Finset.range (g + 1), d (t + (j + 1)) :=
      Finset.sum_nonneg fun j _ => hd _
    have hQt : Q m d y t ≤ Q m d y (t + 1 + g) := Q_mono m d y (by omega)
    have e1 : t + (g + 1) + 1 = t + 1 + g + 1 := by omega
    have e3 : t + (g + 1) = t + 1 + g := by omega
    rw [e1, e3, hs1, hd0]
    refine le_trans h2 (max_le (le_max_left _ _) ?_)
    rw [h1, hs2]
    rcases le_total (Q m d y t) (V m d y t (g + 1) - d t) with h | h
    · rw [max_eq_right h]
      apply le_max_of_le_right
      linarith
    · rw [max_eq_left h]
      apply le_max_of_le_left
      linarith

lemma Q_small (m : ℕ) (d y : ℕ → ℝ) (n : ℕ) (hn : n < m) : Q m d y n = 0 := by
  unfold Q
  apply Finset.sum_eq_zero
  intro t ht
  have ht' := Finset.mem_range.1 ht
  have h0 : postInv m d y t 0 = 0 := by
    rw [postInv_of_ne m d y t 0 (by omega)]
    exact preInv_early m d y t 0 (by omega)
  simp only [expiry, leftover, h0]
  exact min_eq_left (le_max_left _ _)

lemma Q_rec (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (n : ℕ) (hn : m ≤ n) :
    Q m d y n = max (Q m d y (n - 1)) (Q m d y (n - m) + windowSurplus m d y (n - m)) := by
  set i := n - m with hi
  have hn' : n = i + (m - 1) + 1 := by omega
  have hlow := lower m d y hd (m - 1) (by omega) i
  have hup := upper m d y hd (m - 1) (by omega) i
  rw [← hn'] at hlow hup
  have hn1 : i + (m - 1) = n - 1 := by omega
  rw [hn1] at hup
  have hZ : ∑ j ∈ Finset.range (m - 1 + 1), d (i + j) = ∑ j ∈ Finset.range m, d (i + j) := by
    rw [show m - 1 + 1 = m by omega]
  rw [hZ] at hlow hup
  have hws : windowSurplus m d y i = y i - ∑ j ∈ Finset.range m, d (i + j) := rfl
  rw [hws]
  have hVtop := V_top m hm d y i
  have hold : Q m d y i + ∑ j ∈ Finset.range m, preInv m d y i j -
      ∑ j ∈ Finset.range m, d (i + j) ≤ Q m d y (n - 1) := by
    rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · have hm1 : m = 1 := by omega
      rw [I_eq_zero m hm1 d y i]
      have hd0 : 0 ≤ ∑ j ∈ Finset.range m, d (i + j) := Finset.sum_nonneg fun j _ => hd _
      have : Q m d y i ≤ Q m d y (n - 1) := Q_mono m d y (by omega)
      linarith
    · rw [I_eq_S m hm2 d y i]
      have h2 := lower m d y hd (m - 2) (by omega) i
      have e : i + (m - 2) + 1 = n - 1 := by omega
      rw [e] at h2
      have hsplit : ∑ j ∈ Finset.range m, d (i + j) =
          ∑ j ∈ Finset.range (m - 2 + 1), d (i + j) + d (i + (m - 2 + 1)) := by
        have := Finset.sum_range_succ (fun j => d (i + j)) (m - 2 + 1)
        rwa [show m - 2 + 1 + 1 = m by omega] at this
      have hdlast := hd (i + (m - 2 + 1))
      have hV : V m d y i (m - 2) = Q m d y i + S m d y i (m - 2) := rfl
      rw [hV] at h2
      linarith
  apply le_antisymm
  · refine le_trans hup (max_le (le_max_left _ _) ?_)
    rw [hVtop]
    rcases le_total (Q m d y i + ∑ j ∈ Finset.range m, preInv m d y i j) (Q m d y i + y i) with
      h | h
    · rw [max_eq_right h]
      apply le_max_of_le_right
      linarith
    · rw [max_eq_left h]
      exact le_max_of_le_left hold
  · apply max_le
    · exact Q_mono m d y (by omega)
    · have : Q m d y i + y i ≤ V m d y i (m - 1) := by rw [hVtop]; exact le_max_right _ _
      linarith

end FifoExpiryAux

open FifoExpiryAux in
theorem solution (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (hy : ∀ t, 0 ≤ y t)
    (n : ℕ) :
    ∑ t ∈ Finset.range n, expiry m d y t = packing m n d y := by
  obtain ⟨hP0, hPrec, -⟩ := packing_recursion m hm d
  show Q m d y n = packing m n d y
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n m with hn | hn
    · rw [Q_small m d y n hn, hP0 y n hn]
    · rw [Q_rec m hm d y hd n hn, hPrec y n hn, ih (n - 1) (by omega), ih (n - m) (by omega)]
