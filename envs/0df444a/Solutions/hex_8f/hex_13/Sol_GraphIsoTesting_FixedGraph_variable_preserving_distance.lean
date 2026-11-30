-- Prove2me | solution 1 for GraphIsoTesting.FixedGraph.variable_preserving_distance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:08:03.661909+00:00
-- url     : https://prove2.me/submissions/fae7176d-a1b7-4cef-a498-9090b9f388aa

import Mathlib
import Definitions.hex_53.hex_f6.Def_GraphIsoTesting_FixedGraph_ParityGadget

namespace GraphIsoTesting.FixedGraph

lemma VPD_alpha_sum (a : Fin 4) : ∑ l : Fin 3, alphaBit a l = 0 := by
  revert a; decide

lemma VPD_arith (y0 y1 y2 bj z0 z1 z2 : ZMod 2)
    (h0 : z0 = 0 + bj + y0) (h1 : z1 = 0 + bj + y1) (h2 : z2 = 0 + bj + y2)
    (hz : z0 + z1 + z2 = 0) : y0 + y1 + y2 = bj := by
  subst h0 h1 h2; revert y0 y1 y2 bj hz; decide

lemma VPD_rowColumn_inj {m k : ℕ} (A : BinaryMatrix m k) (h : Sparse36 A) (j : Fin m) :
    Function.Injective (rowColumn A h j) := by
  intro a b hab
  unfold rowColumn at hab
  exact (Finset.orderEmbOfFin _ _).injective hab

lemma VPD_mulVec {m k : ℕ} (A : BinaryMatrix m k) (h : Sparse36 A) (x : Fin k → Bit)
    (j : Fin m) : A.mulVec x j = ∑ l : Fin 3, x (rowColumn A h j l) := by
  classical
  have h01 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  unfold rowColumn
  rw [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_filter_of_ne (p := fun i => A j i ≠ 0)
    (fun i _ hi => left_ne_zero_of_mul hi)]
  rw [Finset.sum_congr rfl (fun i hi => by
    rw [h01 _ (Finset.mem_filter.mp hi).2, one_mul])]
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ (Finset.univ.filter fun i => A j i ≠ 0) (h.1 j)]
  rw [Finset.sum_map]
  rfl

lemma VPD_le_union {α : Type} (inst : DecidableEq α) (s t : Finset α) :
    t.card ≤ (s ∪ t).card := Finset.card_le_card Finset.subset_union_right

lemma VPD_mem_sdiff_image {α β : Type} (inst : DecidableEq β) (H : Finset β) (E : Finset α)
    (f : α → β) (y : β) (h1 : y ∈ H) (h2 : ¬ ∃ x ∈ E, f x = y) : y ∈ H \ E.image f := by
  rw [Finset.mem_sdiff, Finset.mem_image]; exact ⟨h1, h2⟩

end GraphIsoTesting.FixedGraph

open GraphIsoTesting.FixedGraph

theorem solution {m k : ℕ} (A : BinaryMatrix m k) (h : Sparse36 A)
    (b : Fin m → Bit) (ν : Equiv.Perm (GadgetVertex m k))
    (hν : VariablePreserving ν) :
    imageDistance A b ≤ gadgetMismatch A h b ν := by
  classical
  obtain ⟨ρ, hρ⟩ := hν
  choose t ht using fun i => (hρ i).2 0
  set x : Fin k → Bit := fun i' => t (ρ.symm i') with hx
  have hvalinj : ∀ i i' σ σ', (valueVertex i σ : GadgetVertex m k) = valueVertex i' σ' ↔
      i = i' ∧ σ = σ' := by
    intro i i' σ σ'; simp [valueVertex]
  have h2 : ∀ σ : ZMod 2, σ = 0 ∨ σ = 1 := by decide
  have hne : ∀ a c : ZMod 2, a ≠ c → a = 1 + c := by decide
  have hval : ∀ i σ, ν (valueVertex i σ) = valueVertex (ρ i) (σ + x (ρ i)) := by
    intro i σ
    have hxi : x (ρ i) = t i := by simp [hx]
    rw [hxi]
    rcases h2 σ with rfl | rfl
    · rw [ht i, zero_add]
    · obtain ⟨t1, h1⟩ := (hρ i).2 1
      rw [h1, hvalinj]
      refine ⟨rfl, ?_⟩
      apply hne
      intro heq
      have : ν (valueVertex i 1) = ν (valueVertex i 0) := by rw [h1, ht i, heq]
      have := (hvalinj i i 1 0).mp (ν.injective this)
      exact absurd this.2 (by decide)
  have hpre : ∀ i' τ, ν.symm (valueVertex i' τ) = valueVertex (ρ.symm i') (τ + x i') := by
    intro i' τ
    rw [Equiv.symm_apply_eq, hval, Equiv.apply_symm_apply]
    have : ∀ a c : ZMod 2, a = a + c + c := by decide
    rw [← this]
  -- the key claim
  have key : ∀ j, A.mulVec x j ≠ b j → ∃ l : Fin 3,
      ¬ ∃ e ∈ (gadgetGraph A h 0).edgeSet, Sym2.map ν e =
        s(assignmentVertex j 0, valueVertex (rowColumn A h j l) (alphaBit 0 l + b j)) := by
    intro j hj
    by_contra hall
    push Not at hall
    obtain ⟨s, hs⟩ : ∃ s, ν s = assignmentVertex j 0 := ⟨ν.symm (assignmentVertex j 0), by simp⟩
    have hadj : ∀ l : Fin 3, (gadgetGraph A h 0).Adj s
        (valueVertex (ρ.symm (rowColumn A h j l)) (alphaBit 0 l + b j + x (rowColumn A h j l))) := by
      intro l
      obtain ⟨e, he, hem⟩ := hall l
      induction e using Sym2.ind with
      | h u v =>
        rw [Sym2.map_mk, Sym2.eq_iff] at hem
        rw [SimpleGraph.mem_edgeSet] at he
        rcases hem with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · have hu' : u = s := ν.injective (hu.trans hs.symm)
          have hv' : v = _ := (Equiv.eq_symm_apply ν).mpr hv
          rw [hpre] at hv'
          rw [← hu', ← hv']; exact he
        · have hu' : v = s := ν.injective (hv.trans hs.symm)
          have hv' : u = _ := (Equiv.eq_symm_apply ν).mpr hu
          rw [hpre] at hv'
          rw [← hu', ← hv']; exact he.symm
    rcases s with ((i | ⟨i, σ⟩) | (j' | ⟨j', a'⟩))
    · have := (hρ i).1
      simp only [variableAnchor] at this
      rw [this] at hs
      simp [assignmentVertex] at hs
    · have := hval i σ
      simp only [valueVertex] at this
      rw [this] at hs
      simp [assignmentVertex] at hs
    · have := hadj 0
      simp [gadgetGraph, gadgetEdge, valueVertex] at this
    · have hl : ∀ l : Fin 3, ∃ l' : Fin 3, rowColumn A h j' l' = ρ.symm (rowColumn A h j l) ∧
          alphaBit a' l' + 0 = alphaBit 0 l + b j + x (rowColumn A h j l) := by
        intro l
        have := hadj l
        simp only [gadgetGraph, SimpleGraph.fromRel_adj, valueVertex] at this
        rcases this.2 with h' | h'
        · simpa [gadgetEdge] using h'
        · simp [gadgetEdge] at h'
      choose f hf using hl
      have finj : Function.Injective f := by
        intro l1 l2 hl12
        apply VPD_rowColumn_inj A h j
        apply ρ.symm.injective
        rw [← (hf l1).1, ← (hf l2).1, hl12]
      have fbij : Function.Bijective f := Finite.injective_iff_bijective.mp finj
      have hsum : ∑ l : Fin 3, alphaBit a' (f l) = 0 := by
        rw [Fintype.sum_bijective f fbij (fun l => alphaBit a' (f l)) (alphaBit a') (fun _ => rfl)]
        exact VPD_alpha_sum a'
      rw [Fin.sum_univ_three] at hsum
      apply hj
      rw [VPD_mulVec A h x j, Fin.sum_univ_three]
      have hal0 : ∀ l : Fin 3, alphaBit 0 l = 0 := by decide
      exact VPD_arith _ _ _ _ _ _ _ (by rw [← add_zero (alphaBit a' _), (hf 0).2, hal0])
        (by rw [← add_zero (alphaBit a' _), (hf 1).2, hal0])
        (by rw [← add_zero (alphaBit a' _), (hf 2).2, hal0]) hsum
  choose! g hg using key
  calc imageDistance A b ≤ hammingDistance (A.mulVec x) b := by
        unfold imageDistance; exact Finset.inf'_le _ (Finset.mem_univ x)
    _ ≤ gadgetMismatch A h b ν := by
        unfold hammingDistance gadgetMismatch edgeMismatch
        refine le_trans ?_ (VPD_le_union _ _ _)
        refine Finset.card_le_card_of_injOn
          (fun j => s(assignmentVertex j 0, valueVertex (rowColumn A h j (g j))
            (alphaBit 0 (g j) + b j))) ?_ ?_
        · intro j hj
          have hj' := (Finset.mem_filter.mp hj).2
          refine VPD_mem_sdiff_image _ _ _ _ _ ?_ ?_
          · rw [SimpleGraph.mem_edgeFinset]
            simp only [gadgetGraph, SimpleGraph.fromRel_adj, SimpleGraph.mem_edgeSet]
            refine ⟨by simp [assignmentVertex, valueVertex], Or.inl ?_⟩
            simp only [assignmentVertex, valueVertex, gadgetEdge]
            exact ⟨g j, rfl, rfl⟩
          · simpa only [SimpleGraph.mem_edgeFinset] using hg j hj'
        · intro j1 _ j2 _ heq
          simp only [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · simpa [assignmentVertex] using h1
          · simp [assignmentVertex, valueVertex] at h1
