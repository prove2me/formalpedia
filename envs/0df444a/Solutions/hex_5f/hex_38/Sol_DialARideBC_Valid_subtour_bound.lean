-- Prove2me | solution 1 for DialARideBC.Valid.subtour_bound
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T17:03:53.500177+00:00
-- url     : https://prove2.me/submissions/d4daf01c-f438-4124-83ac-7f51cdd942e4

import Mathlib
import Definitions.hex_53.hex_ab.Def_DialARideBC_Valid_Model
set_option autoImplicit false
namespace DialARideBC.Valid

lemma arcs_cons_cons (a b : ℕ) (t : List ℕ) : arcs (a :: b :: t) = (a, b) :: arcs (b :: t) := by
  simp [arcs]

lemma arc_count (S : Finset ℕ) : ∀ (w : List ℕ),
    ((arcs w).countP (fun a => decide (a.1 ∈ S ∧ a.2 ∈ S))) + (if w.countP (fun v => decide (v ∈ S)) > 0 then 1 else 0)
      ≤ w.countP (fun v => decide (v ∈ S))
  | [] => by simp [arcs]
  | [a] => by
      by_cases h : a ∈ S <;> simp [arcs, h]
  | a :: b :: t => by
      have ih := arc_count S (b :: t)
      rw [arcs_cons_cons]
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
        simp_all [List.countP_cons] <;> omega

lemma card_le_arcs (S : Finset ℕ) (L : List (ℕ × ℕ)) :
    ∑ i ∈ S, ∑ j ∈ S, (if (i, j) ∈ L then (1:ℝ) else 0)
      ≤ (L.countP (fun a => decide (a.1 ∈ S ∧ a.2 ∈ S)) : ℝ) := by
  have h1 : ∑ i ∈ S, ∑ j ∈ S, (if (i, j) ∈ L then (1:ℝ) else 0)
      = (((S ×ˢ S).filter (fun p => p ∈ L)).card : ℝ) := by
    rw [Finset.card_filter, ← Finset.sum_product']
    push_cast; rfl
  rw [h1]
  have h2 : ((S ×ˢ S).filter (fun p => p ∈ L)) ⊆ (L.filter (fun a => decide (a.1 ∈ S ∧ a.2 ∈ S))).toFinset := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    simp [hp.2, hp.1.1, hp.1.2]
  have h3 := Finset.card_le_card h2
  have h4 := List.toFinset_card_le (L.filter (fun a => decide (a.1 ∈ S ∧ a.2 ∈ S)))
  rw [List.countP_eq_length_filter]
  exact_mod_cast h3.trans h4

theorem main {n : ℕ} {K : Type} [Fintype K] (I : Instance n K) (s : Solution I)
    (S : Finset ℕ) (hS : S ⊆ PD n) (hne : S.Nonempty) :
    xset s.x S ≤ (S.card : ℝ) - 1 := by
  classical
  have hS0 : ∀ v ∈ S, v ≠ 0 ∧ v ≠ 2 * n + 1 := by
    intro v hv
    have := hS hv
    simp only [PD, Finset.mem_Icc] at this
    omega
  -- M k
  set M : K → ℕ := fun k => (fullPath n (s.route k)).countP (fun v => decide (v ∈ S)) with hM
  have hMr : ∀ k, M k = (S.filter (fun v => v ∈ s.route k)).card := by
    intro k
    have hnd := s.nodup k
    have : M k = ((s.route k).countP (fun v => decide (v ∈ S))) := by
      simp only [hM, fullPath, List.countP_cons, List.countP_append]
      have h0 : (0 ∈ S) = False := by
        simp only [eq_iff_iff, iff_false]; intro h; exact (hS0 0 h).1 rfl
      have h1 : (2*n+1 ∈ S) = False := by
        simp only [eq_iff_iff, iff_false]; intro h; exact (hS0 _ h).2 rfl
      simp [h0, h1]
    rw [this, List.countP_eq_length_filter]
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1
    ext v
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, decide_eq_true_eq]
    tauto
  have hsum : ∑ k, (M k : ℝ) = S.card := by
    have : ∑ k, M k = S.card := by
      simp only [hMr, Finset.card_filter]
      rw [Finset.sum_comm]
      rw [Finset.card_eq_sum_ones S]
      apply Finset.sum_congr rfl
      intro v hv
      have := s.served v (hS hv)
      obtain ⟨k, hk, hu⟩ := this
      rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro j _ hj
        have : v ∉ s.route j := fun h => hj (hu j h)
        simp [this]
      · simp
    exact_mod_cast this
  have hper : ∀ k, (∑ i ∈ S, ∑ j ∈ S, s.xk k i j) + (if 0 < M k then (1:ℝ) else 0) ≤ M k := by
    intro k
    have h1 := card_le_arcs S (arcs (fullPath n (s.route k)))
    have h2 := arc_count S (fullPath n (s.route k))
    have h2' : (((arcs (fullPath n (s.route k))).countP (fun a => decide (a.1 ∈ S ∧ a.2 ∈ S)) : ℕ) : ℝ)
        + (if 0 < M k then (1:ℝ) else 0) ≤ M k := by
      have : ((arcs (fullPath n (s.route k))).countP (fun a => decide (a.1 ∈ S ∧ a.2 ∈ S)))
          + (if 0 < M k then 1 else 0) ≤ M k := by
        simpa [hM] using h2
      split_ifs at this ⊢ <;> push_cast <;> [skip; skip] <;> exact_mod_cast this
    simp only [Solution.xk]
    linarith
  obtain ⟨v, hv⟩ := hne
  obtain ⟨k0, hk0, _⟩ := s.served v (hS hv)
  have hk0M : 0 < M k0 := by
    rw [hMr]; exact Finset.card_pos.2 ⟨v, by simp [hv, hk0]⟩
  have hx : xset s.x S = ∑ k, ∑ i ∈ S, ∑ j ∈ S, s.xk k i j := by
    simp only [xset, Solution.x]
    have : ∀ i : ℕ, ∑ j ∈ S, ∑ k, s.xk k i j = ∑ k, ∑ j ∈ S, s.xk k i j :=
      fun i => Finset.sum_comm
    simp only [this]
    exact Finset.sum_comm
  have hge : (1:ℝ) ≤ ∑ k, (if 0 < M k then (1:ℝ) else 0) := by
    calc (1:ℝ) = if 0 < M k0 then (1:ℝ) else 0 := by simp [hk0M]
      _ ≤ _ := Finset.single_le_sum (f := fun k => if 0 < M k then (1:ℝ) else 0)
            (fun k _ => by positivity) (Finset.mem_univ k0)
  have := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hper k)
  rw [Finset.sum_add_distrib, ← hx, hsum] at this
  linarith

end DialARideBC.Valid

theorem solution {n : ℕ} {K : Type} [Fintype K] (I : DialARideBC.Valid.Instance n K) (s : DialARideBC.Valid.Solution I)
    (S : Finset ℕ) (hS : S ⊆ DialARideBC.Valid.PD n) (hne : S.Nonempty) :
    DialARideBC.Valid.xset s.x S ≤ (S.card : ℝ) - 1 :=
  DialARideBC.Valid.main I s S hS hne
