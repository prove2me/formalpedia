-- Prove2me | solution 1 for Erdos617.peel_alpha
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:40:41.973143+00:00
-- url     : https://prove2.me/submissions/cdc4a38e-f586-463e-a590-21d44ba48537

import Mathlib
import Definitions.hex_03.hex_42.Def_E617_Tools

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable {G}

lemma dg_eq_card (v : V) (W : Finset V) : dg G v W = (W.filter (G.Adj v)).card := by
  rw [dg, Finset.card_filter]

lemma dg_union {v : V} {A B : Finset V} (h : Disjoint A B) :
    dg G v (A ∪ B) = dg G v A + dg G v B := by
  unfold dg; rw [Finset.sum_union h]

lemma dg_self_insert {v : V} {W : Finset V} : dg G v (insert v W) = dg G v W := by
  by_cases hv : v ∈ W
  · rw [Finset.insert_eq_of_mem hv]
  · unfold dg; rw [Finset.sum_insert hv]; simp

lemma dg_erase_self (v : V) (W : Finset V) : dg G v (W.erase v) = dg G v W := by
  by_cases hv : v ∈ W
  · conv_rhs => rw [← Finset.insert_erase hv]
    rw [dg_self_insert]
  · rw [Finset.erase_eq_of_notMem hv]

lemma dg_eq_card_of_clq {v : V} {W : Finset V} (h : ∀ w ∈ W, G.Adj v w) : dg G v W = W.card := by
  rw [dg_eq_card, Finset.filter_true_of_mem h]

lemma cr_symm (A B : Finset V) : cr G A B = cr G B A := by
  unfold cr dg
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
  simp [G.adj_comm]

lemma cr_union_left {A B C : Finset V} (h : Disjoint A B) :
    cr G (A ∪ B) C = cr G A C + cr G B C := by
  unfold cr; rw [Finset.sum_union h]

lemma cr_union_right {A B C : Finset V} (h : Disjoint B C) :
    cr G A (B ∪ C) = cr G A B + cr G A C := by
  unfold cr; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun a _ => dg_union h)

lemma cr_singleton_left (v : V) (B : Finset V) : cr G {v} B = dg G v B := by
  simp [cr]

lemma P_union {A B : Finset V} (h : Disjoint A B) :
    P G (A ∪ B) = P G A + P G B + 2 * cr G A B := by
  unfold P
  rw [cr_union_left h, cr_union_right h, cr_union_right h, cr_symm B A]
  ring

lemma P_singleton (v : V) : P G {v} = 0 := by
  simp [P, cr, dg]

lemma P_insert {v : V} {W : Finset V} (hv : v ∉ W) : P G (insert v W) = P G W + 2 * dg G v W := by
  rw [Finset.insert_eq, P_union (Finset.disjoint_singleton_left.mpr hv), P_singleton,
    cr_singleton_left]
  ring

lemma P_of_clq {W : Finset V} (h : Clq G W) : P G W = W.card * (W.card - 1) := by
  unfold P cr
  calc ∑ a ∈ W, dg G a W = ∑ _a ∈ W, (W.card - 1) := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [← dg_erase_self, dg_eq_card_of_clq, Finset.card_erase_of_mem ha]
        intro w hw
        exact h a ha w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm
    _ = W.card * (W.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

lemma indep_insert {v : V} {S : Finset V} (hS : Indep G S) (hv : ∀ x ∈ S, ¬ G.Adj v x) :
    Indep G (insert v S) := by
  intro x hx y hy hxy
  rw [Finset.mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact absurd rfl hxy
  · exact hv y hy
  · exact fun h => hv x hx h.symm
  · exact hS x hx y hy hxy

/-- A seven-vertex admissible set is not a clique; more precisely the clique `B` of size six
absorbs at most one neighbour of any outside vertex. -/
lemma Adm.dg_clq6_le_one {W B : Finset V} (hA : Adm G W) (hBW : B ⊆ W) (hB : B.card = 6)
    (hq : Clq G B) {x : V} (hx : x ∈ W) (hxB : x ∉ B) : dg G x B ≤ 1 := by
  have h7 : (insert x B).card = 7 := by rw [Finset.card_insert_of_notMem hxB, hB]
  have hsub : insert x B ⊆ W := Finset.insert_subset hx hBW
  have := hA _ hsub h7
  rw [P_insert hxB, P_of_clq hq, hB] at this
  omega

end Erdos617
end

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem solution {W B : Finset V} {s : ℕ} (hA : Adm G W) (hα : AlphaLe G W (s + 1)) (hs : s ≤ 4)
    (hBW : B ⊆ W) (hB : B.card = 6) (hq : Clq G B) : AlphaLe G (W \ B) s := by
  intro I hI hInd
  have hIW : I ⊆ W := hI.trans Finset.sdiff_subset
  have hIc : I.card ≤ s + 1 := hα I hIW hInd
  -- the vertices of B adjacent to some vertex of I
  set T := I.biUnion (fun x => B.filter (G.Adj x)) with hT
  have hTc : T.card ≤ I.card := by
    calc T.card ≤ ∑ x ∈ I, (B.filter (G.Adj x)).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ I, 1 := Finset.sum_le_sum (fun x hx => by
          rw [← dg_eq_card]
          exact hA.dg_clq6_le_one hBW hB hq (hIW hx) (Finset.mem_sdiff.mp (hI hx)).2)
      _ = I.card := by simp
  have hTB : T ⊆ B := Finset.biUnion_subset.mpr (fun x _ => Finset.filter_subset _ _)
  obtain ⟨b, hbB, hbT⟩ : ∃ b ∈ B, b ∉ T := by
    by_contra hcon
    push Not at hcon
    have : B ⊆ T := hcon
    have := Finset.card_le_card this
    omega
  have hbI : b ∉ I := fun h => (Finset.mem_sdiff.mp (hI h)).2 hbB
  have hInd' : Indep G (insert b I) := by
    refine indep_insert hInd (fun x hx hadj => hbT ?_)
    rw [hT, Finset.mem_biUnion]
    exact ⟨x, hx, Finset.mem_filter.mpr ⟨hbB, hadj.symm⟩⟩
  have := hα _ (Finset.insert_subset (hBW hbB) hIW) hInd'
  rw [Finset.card_insert_of_notMem hbI] at this
  omega
