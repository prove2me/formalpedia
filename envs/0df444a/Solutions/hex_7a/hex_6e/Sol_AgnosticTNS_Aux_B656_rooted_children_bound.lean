-- Prove2me | solution 1 for AgnosticTNS.Aux.B656.rooted_children_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:28:20.890104+00:00
-- url     : https://prove2.me/submissions/4cee2b47-cc1c-4bbc-9aab-5b243e48e5cf

import Mathlib
open Classical
namespace AgnosticTNS.Aux.B656pf

variable {n : ℕ} {T : SimpleGraph (Fin n)}

lemma tri (hT : T.IsTree) (a b c : Fin n) : T.dist a c ≤ T.dist a b + T.dist b c :=
  hT.connected.dist_triangle

lemma dist_zero_iff (hT : T.IsTree) {a b : Fin n} : T.dist a b = 0 ↔ a = b := by
  constructor
  · intro h
    rcases (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable).1 h with h | h
    · exact h
    · exact absurd (hT.connected.preconnected a b) h
  · rintro rfl; exact SimpleGraph.dist_self

lemma dist_adj {a b : Fin n} (h : T.Adj a b) : T.dist a b = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr h

lemma exists_pen (hT : T.IsTree) {a u : Fin n} {m : ℕ} (h : T.dist a u = m + 1) :
    ∃ w, T.Adj w u ∧ T.dist a w = m := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist a u
  cases hr : p.reverse with
  | nil => simp at h
  | cons hadj rest =>
    rename_i w
    have hlen : rest.length + 1 = m + 1 := by
      have := congrArg SimpleGraph.Walk.length hr
      simp [SimpleGraph.Walk.length_reverse] at this; omega
    have h1 : T.dist a w ≤ m := by
      rw [SimpleGraph.dist_comm]; have := SimpleGraph.dist_le rest; omega
    have h2 := tri hT a w u
    rw [SimpleGraph.dist_comm (u := w), dist_adj hadj] at h2
    exact ⟨w, hadj.symm, by omega⟩

lemma exists_fst (hT : T.IsTree) {a u : Fin n} {m : ℕ} (h : T.dist a u = m + 1) :
    ∃ c, T.Adj a c ∧ T.dist c u = m := by
  rw [SimpleGraph.dist_comm] at h
  obtain ⟨c, hc, hd⟩ := exists_pen hT h
  exact ⟨c, hc.symm, by rw [SimpleGraph.dist_comm]; exact hd⟩


lemma children_le (hT : T.IsTree) (ℓ : Fin n) (Δ : ℕ) (hΔ : ∀ v, T.degree v ≤ Δ)
    (hℓ : T.degree ℓ ≤ 1) (u : Fin n) :
    (Finset.univ.filter fun v => T.Adj u v ∧ T.dist ℓ v = T.dist ℓ u + 1).card + 1 ≤ max 2 Δ := by
  have hsub : (Finset.univ.filter fun v => T.Adj u v ∧ T.dist ℓ v = T.dist ℓ u + 1) ⊆
      T.neighborFinset u := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact (SimpleGraph.mem_neighborFinset _ _ _).2 hv.1
  by_cases hu : u = ℓ
  · subst hu
    have := (Finset.card_le_card hsub).trans (le_of_eq (T.card_neighborFinset_eq_degree u))
    omega
  · obtain ⟨m, hm⟩ : ∃ m, T.dist ℓ u = m + 1 := by
      rcases Nat.exists_eq_succ_of_ne_zero (fun h => hu ((dist_zero_iff hT).1 h).symm) with ⟨m, hm⟩
      exact ⟨m, hm⟩
    obtain ⟨w, hw, hdw⟩ := exists_pen hT hm
    have hsub' : (Finset.univ.filter fun v => T.Adj u v ∧ T.dist ℓ v = T.dist ℓ u + 1) ⊆
        (T.neighborFinset u).erase w := by
      intro v hv
      have hv' := hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv'
      refine Finset.mem_erase.2 ⟨?_, hsub hv⟩
      rintro rfl; omega
    have hwmem : w ∈ T.neighborFinset u := (SimpleGraph.mem_neighborFinset _ _ _).2 hw.symm
    have := Finset.card_le_card hsub'
    rw [Finset.card_erase_of_mem hwmem, T.card_neighborFinset_eq_degree] at this
    have hd := hΔ u
    have hpos : 0 < T.degree u := by
      rw [← T.card_neighborFinset_eq_degree]; exact Finset.card_pos.2 ⟨w, hwmem⟩
    omega

lemma exists_deg_two (hT : T.IsTree) (hn : 3 ≤ n) : ∃ v, 2 ≤ T.degree v := by
  by_contra h
  push Not at h
  have hsum := T.sum_degrees_eq_twice_card_edges
  have hE : T.edgeFinset.card + 1 = n := by
    have := hT.card_edgeFinset; simpa using this
  have : ∑ v, T.degree v ≤ ∑ _v : Fin n, 1 := Finset.sum_le_sum fun v _ => by
    have := h v; omega
  simp at this
  omega

end AgnosticTNS.Aux.B656pf

open Classical AgnosticTNS.Aux.B656pf in
theorem solution {m : ℕ} (T : SimpleGraph (Fin m)) (hT : T.IsTree) (ℓ : Fin m) (Δ : ℕ)
    (hΔ : ∀ v, T.degree v ≤ Δ) (hℓ : T.degree ℓ ≤ 1) :
    (∀ u, (Finset.univ.filter fun v => T.Adj u v ∧ T.dist ℓ v = T.dist ℓ u + 1).card + 1 ≤
      max 2 Δ) ∧
    (3 ≤ m → ∀ u, (Finset.univ.filter fun v => T.Adj u v ∧ T.dist ℓ v = T.dist ℓ u + 1).card + 1 ≤
      Δ) := by
  refine ⟨children_le hT ℓ Δ hΔ hℓ, fun hm u => ?_⟩
  obtain ⟨v, hv⟩ := exists_deg_two hT hm
  have h2 : 2 ≤ Δ := hv.trans (hΔ v)
  have := children_le hT ℓ Δ hΔ hℓ u
  rw [max_eq_right h2] at this
  exact this
