-- Prove2me | solution 1 for PunctSketch.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:15:54.381429+00:00
-- url     : https://prove2.me/submissions/036f3e57-b20c-4003-b253-b08850da54fa

import Mathlib
import Definitions.hex_5c.hex_51.Def_PunctSketch_sketch
import Definitions.hex_38.hex_b3.Def_PunctSketch_puncture

open Polynomial PunctSketch

theorem punctSketch_puncturePoly_natDegree {n Q : ℕ} [Fact Q.Prime] (α : Fin n → ZMod Q)
    (F : Finset (Fin n)) : (puncturePoly α F).natDegree = F.card := by
  unfold puncturePoly
  exact natDegree_finsetProd_X_sub_C_eq_card F α

theorem punctSketch_puncturePoly_eval_eq_zero {n Q : ℕ} [Fact Q.Prime] (α : Fin n → ZMod Q)
    (F : Finset (Fin n)) (u : Fin n) (hu : u ∈ F) : (puncturePoly α F).eval (α u) = 0 := by
  unfold puncturePoly
  rw [eval_prod]
  exact Finset.prod_eq_zero hu (by simp)

open Classical in
theorem punctSketch_lemma_4_1' {n Q : ℕ} [Fact Q.Prime] (α : Fin n → ZMod Q)
    (G : SimpleGraph (Fin n)) (F : Finset (Fin n)) (v : Fin n) (t : ℕ) :
    puncture α F (sketch G α v) v t =
      ∑ u ∈ Finset.univ.filter (fun u => G.Adj v u ∧ u ∉ F),
        ((sgn u v : ℤ) : ZMod Q) * (α v * α u) ^ t * (puncturePoly α F).eval (α v) *
          (puncturePoly α F).eval (α u) := by
  have hP : ∀ x : ZMod Q, (puncturePoly α F).eval x =
      ∑ i ∈ Finset.range (F.card + 1), (puncturePoly α F).coeff i * x ^ i := by
    intro x
    rw [eval_eq_sum_range' (n := F.card + 1)]
    rw [punctSketch_puncturePoly_natDegree]; omega
  have key : ∑ i ∈ Finset.range (F.card + 1), (puncturePoly α F).coeff i * sketch G α v (t + i) =
      ∑ u, ((signedAdj G v u : ℤ) : ZMod Q) * α u ^ t * (puncturePoly α F).eval (α u) := by
    simp only [sketch, Finset.mul_sum, hP]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  unfold puncture
  rw [key, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : u ∈ F
  · simp [hu, punctSketch_puncturePoly_eval_eq_zero α F u hu]
  · by_cases hadj : G.Adj v u
    · simp only [signedAdj, hadj, hu, not_false_eq_true, and_self, if_true]
      ring
    · simp [signedAdj, hadj]

theorem punctSketch_sgn_swap {n : ℕ} (u v : Fin n) : sgn u v = - sgn v u := by
  unfold sgn
  rw [← Int.sign_neg]; congr 1; ring

theorem punctSketch_sgn_self {n : ℕ} (v : Fin n) : sgn v v = 0 := by
  simp [sgn]

open Classical in
theorem solution {n Q : ℕ} [Fact Q.Prime] (α : Fin n → ZMod Q) (G : SimpleGraph (Fin n))
    (F C : Finset (Fin n)) (d k : ℕ) (hF : F.card < k) (hC : Disjoint C F) (t : ℕ)
    (ht : t + F.card < 2 * d + k) :
    ∑ v ∈ C, PunctSketch.puncture α F (PunctSketch.sketch G α v) v t =
      ∑ v ∈ C, ∑ u ∈ Finset.univ.filter (fun u => G.Adj v u ∧ u ∉ C ∧ u ∉ F),
        ((PunctSketch.sgn u v : ℤ) : ZMod Q) * (α v * α u) ^ t *
          (PunctSketch.puncturePoly α F).eval (α v) *
          (PunctSketch.puncturePoly α F).eval (α u) := by
  set f : Fin n → Fin n → ZMod Q := fun v u =>
    ((sgn u v : ℤ) : ZMod Q) * (α v * α u) ^ t * (puncturePoly α F).eval (α v) *
      (puncturePoly α F).eval (α u) with hf
  have hanti : ∀ v u, f u v = - f v u := by
    intro v u
    simp only [hf, punctSketch_sgn_swap v u, Int.cast_neg]
    ring
  simp only [punctSketch_lemma_4_1']
  have hsplit : ∀ v ∈ C,
      ∑ u ∈ Finset.univ.filter (fun u => G.Adj v u ∧ u ∉ F), f v u =
        ∑ u ∈ Finset.univ.filter (fun u => G.Adj v u ∧ u ∉ C ∧ u ∉ F), f v u +
          ∑ u ∈ C, (if G.Adj v u then f v u else 0) := by
    intro v _
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun u => G.Adj v u ∧ u ∉ F)) (fun u => u ∈ C), add_comm]
    congr 1
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    · rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h3, h1⟩
      · rintro ⟨h3, h1⟩; exact ⟨⟨h1, Finset.disjoint_left.mp hC h3⟩, h3⟩
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, add_eq_left]
  rw [← Finset.sum_product' (f := fun v u => if G.Adj v u then f v u else 0)]
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨v, u⟩ _
    simp only
    by_cases h : G.Adj v u
    · simp [h, h.symm, hanti v u]
    · have h' : ¬ G.Adj u v := fun h' => h h'.symm
      simp [h, h']
  · rintro ⟨v, u⟩ _ hne heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, -⟩ := heq
    simp at hne
  · rintro ⟨v, u⟩ hp
    simpa [Finset.mem_product, and_comm] using hp
  · rintro ⟨v, u⟩ _
    rfl
