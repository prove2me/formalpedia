-- Prove2me | solution 1 for Erdos617.terminal
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:42:47.817981+00:00
-- url     : https://prove2.me/submissions/8338aaf9-b150-4daa-9675-bef6f55b7f87

import Mathlib
import Definitions.hex_3d.hex_f3.Def_E617_Pairs
import Theorems.hex_52.hex_80.Thm_Erdos617_nn_clq
import Theorems.hex_f6.hex_be.Thm_Erdos617_cover_two_alpha2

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

lemma Clq.mono {S T : Finset V} (h : Clq G T) (hST : S ⊆ T) : Clq G S :=
  fun x hx y hy hxy => h x (hST hx) y (hST hy) hxy

lemma hasK6_of_clq {W B : Finset V} (hB : B ⊆ W) (hc : 6 ≤ B.card) (hq : Clq G B) :
    HasK6 G W := by
  obtain ⟨B', hB', hc'⟩ := Finset.exists_subset_card_eq hc
  exact ⟨B', hB'.trans hB, hc', hq.mono hB'⟩

lemma clq_insert {v : V} {S : Finset V} (hS : Clq G S) (hv : ∀ x ∈ S, x ≠ v → G.Adj v x) :
    Clq G (insert v S) := by
  intro x hx y hy hxy
  rw [Finset.mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact absurd rfl hxy
  · exact hv y hy (Ne.symm hxy)
  · exact (hv x hx hxy).symm
  · exact hS x hx y hy hxy

end Erdos617
end

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma nb_subset (v : V) (W : Finset V) : nb G v W ⊆ W :=
  (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)

lemma nn_subset (v : V) (W : Finset V) : nn G v W ⊆ W :=
  (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)

lemma mem_nb {v x : V} {W : Finset V} : x ∈ nb G v W ↔ x ∈ W ∧ G.Adj v x := by
  unfold nb; rw [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨fun e => by subst e; exact G.irrefl h', h⟩, h'⟩

lemma mem_nn {v x : V} {W : Finset V} : x ∈ nn G v W ↔ x ∈ W ∧ x ≠ v ∧ ¬ G.Adj v x := by
  unfold nn; rw [Finset.mem_filter, Finset.mem_erase]; tauto

lemma v_not_mem_nb (v : V) (W : Finset V) : v ∉ nb G v W := by
  rw [mem_nb]; exact fun h => G.irrefl h.2

lemma disjoint_nb_nn (v : V) (W : Finset V) : Disjoint (nb G v W) (nn G v W) := by
  rw [Finset.disjoint_left]; intro x h1 h2; rw [mem_nb] at h1; rw [mem_nn] at h2; exact h2.2.2 h1.2

lemma card_nb (v : V) (W : Finset V) : (nb G v W).card = dg G v W := by
  rw [← dg_erase_self, dg_eq_card]; rfl

end Erdos617
end

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem solution {C : Finset V} (hA : Adm G C) (hα : AlphaLe G C 2) (hK : ¬ HasK6 G C)
    {w : V} (hw : w ∈ C) (h5 : (nn G w C).card = 5) (h7 : 7 ≤ dg G w C) : False := by
  set A := nn G w C with hAdef
  set B := nb G w C with hBdef
  have hAq : Clq G A := nn_clq hw hα
  have hPA : P G A = 20 := by rw [P_of_clq hAq, h5]
  have hAC : A ⊆ C := nn_subset w C
  have hBC : B ⊆ C := nb_subset w C
  have hdisj : Disjoint B A := disjoint_nb_nn w C
  -- (i) the seven-set cap
  have cap : ∀ b ∈ B, ∀ c ∈ B, b ≠ c →
      dg G b A + dg G c A + (if G.Adj b c then 1 else 0) ≤ 6 := by
    intro b hb c hc hbc
    have hbA : b ∉ A := Finset.disjoint_left.mp hdisj hb
    have hcA : c ∉ A := Finset.disjoint_left.mp hdisj hc
    have hbn : b ∉ insert c A := by
      rw [Finset.mem_insert, not_or]; exact ⟨hbc, hbA⟩
    have hcard : (insert b (insert c A)).card = 7 := by
      rw [Finset.card_insert_of_notMem hbn, Finset.card_insert_of_notMem hcA, h5]
    have hsub : insert b (insert c A) ⊆ C :=
      Finset.insert_subset (hBC hb) (Finset.insert_subset (hBC hc) hAC)
    have := hA _ hsub hcard
    rw [P_insert hbn, P_insert hcA, hPA] at this
    have : dg G b (insert c A) = (if G.Adj b c then 1 else 0) + dg G b A := by
      unfold dg; rw [Finset.sum_insert hcA]
    omega
  -- (ii) non-adjacent pairs of `B` dominate `A`
  have dom : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → ¬ G.Adj b c → 5 ≤ dg G b A + dg G c A := by
    intro b hb c hc hbc nbc
    have := cover_two_alpha2 hAC (hBC hb) (hBC hc) (Finset.disjoint_left.mp hdisj hb)
      (Finset.disjoint_left.mp hdisj hc) hbc nbc hα
    omega
  set D := B.filter (fun b => 3 ≤ dg G b A)
  set E := B.filter (fun b => ¬ 3 ≤ dg G b A)
  have hDE : D.card + E.card = B.card := Finset.card_filter_add_card_filter_not _
  have hDind : Indep G D := by
    intro b hb c hc hbc hadj
    rw [Finset.mem_filter] at hb hc
    have := cap b hb.1 c hc.1 hbc
    simp [hadj] at this; omega
  have hD2 : D.card ≤ 2 := hα D ((Finset.filter_subset _ _).trans hBC) hDind
  have hEq : Clq G E := by
    intro b hb c hc hbc
    rw [Finset.mem_filter] at hb hc
    by_contra nbc
    have := dom b hb.1 c hc.1 hbc nbc
    omega
  have hwE : w ∉ E := fun h => v_not_mem_nb w C ((Finset.filter_subset _ _) h)
  have hBc : B.card = dg G w C := card_nb w C
  have hq : Clq G (insert w E) :=
    clq_insert hEq (fun x hx _ => (mem_nb.mp ((Finset.filter_subset _ _) hx)).2)
  have hsub : insert w E ⊆ C := Finset.insert_subset hw ((Finset.filter_subset _ _).trans hBC)
  exact hK (hasK6_of_clq hsub (by rw [Finset.card_insert_of_notMem hwE]; omega) hq)
