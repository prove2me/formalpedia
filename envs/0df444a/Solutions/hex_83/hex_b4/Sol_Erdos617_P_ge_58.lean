-- Prove2me | solution 1 for Erdos617.P_ge_58
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:42:47.760403+00:00
-- url     : https://prove2.me/submissions/b730c5ca-622c-4af5-aac4-1b9c7c35e475

import Mathlib
import Definitions.hex_3d.hex_f3.Def_E617_Pairs
import Theorems.hex_98.hex_c1.Thm_Erdos617_P_split
import Theorems.hex_52.hex_80.Thm_Erdos617_nn_clq
import Theorems.hex_8e.hex_aa.Thm_Erdos617_cr_rest2_N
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

lemma dg_le_card (v : V) (W : Finset V) : dg G v W ≤ W.card := by
  rw [dg_eq_card]; exact Finset.card_filter_le _ _

lemma dg_self_insert {v : V} {W : Finset V} : dg G v (insert v W) = dg G v W := by
  by_cases hv : v ∈ W
  · rw [Finset.insert_eq_of_mem hv]
  · unfold dg; rw [Finset.sum_insert hv]; simp

lemma dg_erase_self (v : V) (W : Finset V) : dg G v (W.erase v) = dg G v W := by
  by_cases hv : v ∈ W
  · conv_rhs => rw [← Finset.insert_erase hv]
    rw [dg_self_insert]
  · rw [Finset.erase_eq_of_notMem hv]

lemma dg_le_card_erase {v : V} {W : Finset V} (hv : v ∈ W) : dg G v W ≤ W.card - 1 := by
  rw [← dg_erase_self, ← Finset.card_erase_of_mem hv]; exact dg_le_card _ _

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

lemma P_le (W : Finset V) : P G W ≤ W.card * (W.card - 1) := by
  unfold P cr
  calc ∑ a ∈ W, dg G a W ≤ ∑ _a ∈ W, (W.card - 1) :=
        Finset.sum_le_sum (fun a ha => dg_le_card_erase ha)
    _ = W.card * (W.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

lemma P_eq_sum (W : Finset V) : P G W = ∑ v ∈ W, dg G v W := rfl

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

lemma v_not_mem_nn (v : V) (W : Finset V) : v ∉ nn G v W := by
  rw [mem_nn]; exact fun h => h.2.1 rfl

lemma disjoint_nb_nn (v : V) (W : Finset V) : Disjoint (nb G v W) (nn G v W) := by
  rw [Finset.disjoint_left]; intro x h1 h2; rw [mem_nb] at h1; rw [mem_nn] at h2; exact h2.2.2 h1.2

lemma card_nb (v : V) (W : Finset V) : (nb G v W).card = dg G v W := by
  rw [← dg_erase_self, dg_eq_card]; rfl

lemma split_eq {v : V} {W : Finset V} (hv : v ∈ W) :
    W = insert v (nb G v W ∪ nn G v W) := by
  ext x
  rw [Finset.mem_insert, Finset.mem_union, mem_nb, mem_nn]
  constructor
  · intro hx
    by_cases h : x = v
    · left; exact h
    · right; by_cases ha : G.Adj v x
      · left; exact ⟨hx, ha⟩
      · right; exact ⟨hx, h, ha⟩
  · rintro (rfl | ⟨h, _⟩ | ⟨h, _⟩) <;> assumption

lemma card_split {v : V} {W : Finset V} (hv : v ∈ W) :
    W.card = 1 + dg G v W + (nn G v W).card := by
  conv_lhs => rw [split_eq (G := G) hv]
  rw [Finset.card_insert_of_notMem, Finset.card_union_of_disjoint (disjoint_nb_nn v W), card_nb]
  · ring
  · rw [Finset.mem_union, not_or]; exact ⟨v_not_mem_nb v W, v_not_mem_nn v W⟩

lemma dg_split {v x : V} {W : Finset V} (hv : v ∈ W) (hx : x ∈ nb G v W) :
    dg G x W = 1 + dg G x (nb G v W) + dg G x (nn G v W) := by
  conv_lhs => rw [split_eq (G := G) hv]
  have hvn : v ∉ nb G v W ∪ nn G v W := by
    rw [Finset.mem_union, not_or]; exact ⟨v_not_mem_nb v W, v_not_mem_nn v W⟩
  unfold dg
  rw [Finset.sum_insert hvn, Finset.sum_union (disjoint_nb_nn v W)]
  have : G.Adj x v := (mem_nb.mp hx).2.symm
  simp [this]; ring

lemma card_nn_le_five {x : V} {U : Finset V} (hx : x ∈ U) (hα : AlphaLe G U 2)
    (hK : ¬ HasK6 G U) : (nn G x U).card ≤ 5 := by
  by_contra h
  exact hK (hasK6_of_clq (nn_subset x U) (by omega) (nn_clq hx hα))

lemma dg_ge_of_alpha2 {x : V} {U : Finset V} (hx : x ∈ U) (hα : AlphaLe G U 2)
    (hK : ¬ HasK6 G U) : U.card ≤ dg G x U + 6 := by
  have := card_split (G := G) hx
  have := card_nn_le_five hx hα hK
  omega

end Erdos617
end

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma rest2_eq {N : Finset V} {p q : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) :
    N = insert p (insert q (rest2 N p q)) := by
  unfold rest2
  rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hpq.symm, hq⟩), Finset.insert_erase hp]

lemma p_not_mem_rest2 (N : Finset V) (p q : V) : p ∉ rest2 N p q := by
  unfold rest2; simp

lemma q_not_mem_rest2 (N : Finset V) (p q : V) : q ∉ rest2 N p q := by
  unfold rest2; simp

lemma rest2_subset (N : Finset V) (p q : V) : rest2 N p q ⊆ N :=
  (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)

lemma card_rest2 {N : Finset V} {p q : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) :
    (rest2 N p q).card + 2 = N.card := by
  have h := rest2_eq hp hq hpq
  have hpn : p ∉ insert q (rest2 N p q) := by
    rw [Finset.mem_insert, not_or]; exact ⟨hpq, p_not_mem_rest2 N p q⟩
  conv_rhs => rw [h]
  rw [Finset.card_insert_of_notMem hpn, Finset.card_insert_of_notMem (q_not_mem_rest2 N p q)]

lemma sum_rest2 {N : Finset V} {p q : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) (f : V → ℕ) :
    ∑ x ∈ N, f x = f p + f q + ∑ x ∈ rest2 N p q, f x := by
  have hpn : p ∉ insert q (rest2 N p q) := by
    rw [Finset.mem_insert, not_or]; exact ⟨hpq, p_not_mem_rest2 N p q⟩
  conv_lhs => rw [rest2_eq hp hq hpq]
  rw [Finset.sum_insert hpn, Finset.sum_insert (q_not_mem_rest2 N p q)]; ring

lemma P_rest2 {N : Finset V} {p q : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) :
    P G N = P G (rest2 N p q) + 2 * (dg G p (rest2 N p q) + dg G q (rest2 N p q))
      + 2 * (if G.Adj p q then 1 else 0) := by
  have hpn : p ∉ insert q (rest2 N p q) := by
    rw [Finset.mem_insert, not_or]; exact ⟨hpq, p_not_mem_rest2 N p q⟩
  conv_lhs => rw [rest2_eq hp hq hpq]
  rw [P_insert hpn, P_insert (q_not_mem_rest2 N p q)]
  unfold dg; rw [Finset.sum_insert (q_not_mem_rest2 N p q)]; ring

lemma exists_nonadj_pair {S : Finset V} (h : ¬ Clq G S) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ G.Adj a b := by
  unfold Clq at h; push Not at h
  obtain ⟨a, ha, b, hb, hab, h⟩ := h
  exact ⟨a, ha, b, hb, hab, h⟩

end Erdos617
end

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem solution {U : Finset V} (hU : U.card = 11) (hα : AlphaLe G U 2) (hK : ¬ HasK6 G U) :
    58 ≤ P G U := by
  have hdeg : ∀ x ∈ U, 5 ≤ dg G x U := by
    intro x hx; have := dg_ge_of_alpha2 hx hα hK; omega
  by_cases hex : ∃ x ∈ U, dg G x U = 5
  swap
  · push Not at hex
    have : ∀ x ∈ U, 6 ≤ dg G x U := fun x hx => by
      have := hdeg x hx; have := hex x hx; omega
    rw [P_eq_sum]
    calc 58 ≤ ∑ _x ∈ U, 6 := by rw [Finset.sum_const, smul_eq_mul, hU]; omega
      _ ≤ ∑ x ∈ U, dg G x U := Finset.sum_le_sum this
  obtain ⟨x, hx, hx5⟩ := hex
  have hAc : (nn G x U).card = 5 := by have := card_split (G := G) hx; omega
  have hBc : (nb G x U).card = 5 := by rw [card_nb, hx5]
  have hAq : Clq G (nn G x U) := nn_clq hx hα
  have hPA : P G (nn G x U) = 20 := by rw [P_of_clq hAq, hAc]
  have hsplit := P_split (G := G) hx
  rw [hx5, hPA] at hsplit
  -- some pair of `(nb G x U)` is non-adjacent
  have hBnq : ¬ Clq G (nb G x U) := by
    intro hq
    have hq' : Clq G (insert x (nb G x U)) :=
      clq_insert hq (fun y hy _ => (mem_nb.mp hy).2)
    exact hK (hasK6_of_clq (Finset.insert_subset hx (nb_subset x U))
      (by rw [Finset.card_insert_of_notMem (v_not_mem_nb x U)]; omega) hq')
  obtain ⟨b, hb, c, hc, hbc, nbc⟩ := exists_nonadj_pair hBnq
  have hdisj : Disjoint (nb G x U) (nn G x U) := disjoint_nb_nn x U
  have hdom := cover_two_alpha2 (nn_subset x U) (nb_subset x U hb) (nb_subset x U hc)
    (Finset.disjoint_left.mp hdisj hb) (Finset.disjoint_left.mp hdisj hc) hbc nbc hα
  rw [hAc] at hdom
  have hOc : (rest2 (nb G x U) b c).card = 3 := by have := card_rest2 hb hc hbc; omega
  -- each other vertex of `(nb G x U)` has degree at least five
  have hO : ∀ o ∈ (rest2 (nb G x U) b c), 4 ≤ dg G o (nn G x U) + dg G o (nb G x U) := by
    intro o ho
    have hoB : o ∈ (nb G x U) := rest2_subset (nb G x U) b c ho
    have := dg_split (G := G) hx hoB
    have := hdeg o (nb_subset x U hoB)
    omega
  have hsumO : 4 * 3 ≤ ∑ o ∈ (rest2 (nb G x U) b c), (dg G o (nn G x U) + dg G o (nb G x U)) := by
    calc 4 * 3 = ∑ _o ∈ (rest2 (nb G x U) b c), 4 := by rw [Finset.sum_const, smul_eq_mul, hOc]
      _ ≤ ∑ o ∈ (rest2 (nb G x U) b c), (dg G o (nn G x U) + dg G o (nb G x U)) := Finset.sum_le_sum hO
  rw [Finset.sum_add_distrib] at hsumO
  -- `P (nb G x U) + 2 cr (nb G x U) (nn G x U)`
  have hPB := P_rest2 (G := G) hb hc hbc
  simp only [nbc, if_false, mul_zero, add_zero] at hPB
  have hcrBA : cr G (nb G x U) (nn G x U) = dg G b (nn G x U) + dg G c (nn G x U) + ∑ o ∈ (rest2 (nb G x U) b c), dg G o (nn G x U) := by
    unfold cr; exact sum_rest2 hb hc hbc _
  have hcrOB : ∑ o ∈ (rest2 (nb G x U) b c), dg G o (nb G x U) = P G (rest2 (nb G x U) b c) + dg G b (rest2 (nb G x U) b c) + dg G c (rest2 (nb G x U) b c) := by
    have := cr_rest2_N (G := G) hb hc hbc
    unfold cr at this; exact this
  have hPO := P_le (G := G) (rest2 (nb G x U) b c)
  rw [hOc] at hPO
  omega
