-- Prove2me | solution 1 for Erdos617.clq_of_P
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:41:28.611765+00:00
-- url     : https://prove2.me/submissions/36a2dc04-d618-4723-af17-2aeadf1288fc

import Mathlib
import Definitions.hex_3d.hex_f3.Def_E617_Pairs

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

lemma card_rest2 {N : Finset V} {p q : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) :
    (rest2 N p q).card + 2 = N.card := by
  have h := rest2_eq hp hq hpq
  have hpn : p ∉ insert q (rest2 N p q) := by
    rw [Finset.mem_insert, not_or]; exact ⟨hpq, p_not_mem_rest2 N p q⟩
  conv_rhs => rw [h]
  rw [Finset.card_insert_of_notMem hpn, Finset.card_insert_of_notMem (q_not_mem_rest2 N p q)]

lemma P_rest2 {N : Finset V} {p q : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) :
    P G N = P G (rest2 N p q) + 2 * (dg G p (rest2 N p q) + dg G q (rest2 N p q))
      + 2 * (if G.Adj p q then 1 else 0) := by
  have hpn : p ∉ insert q (rest2 N p q) := by
    rw [Finset.mem_insert, not_or]; exact ⟨hpq, p_not_mem_rest2 N p q⟩
  conv_lhs => rw [rest2_eq hp hq hpq]
  rw [P_insert hpn, P_insert (q_not_mem_rest2 N p q)]
  unfold dg; rw [Finset.sum_insert (q_not_mem_rest2 N p q)]; ring

end Erdos617
end

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem solution {S : Finset V} (h : S.card * (S.card - 1) ≤ P G S) : Clq G S := by
  intro x hx y hy hxy
  by_contra hadj
  have hP := P_rest2 (G := G) hx hy hxy
  have h1 := P_le (G := G) (rest2 S x y)
  have h2 := card_rest2 hx hy hxy
  have h3 := dg_le_card (G := G) x (rest2 S x y)
  have h4 := dg_le_card (G := G) y (rest2 S x y)
  simp [hadj] at hP
  set k := (rest2 S x y).card
  have : S.card = k + 2 := by omega
  rw [this] at h
  have : (k + 2) * (k + 2 - 1) = k * (k - 1) + 4 * k + 2 := by
    rcases k with _ | k
    · simp
    · simp; ring
  nlinarith
