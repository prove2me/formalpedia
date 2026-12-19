-- Prove2me | solution 1 for Erdos617.cr_rest2_N
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:40:42.018301+00:00
-- url     : https://prove2.me/submissions/05156d83-929d-4638-9daf-cc2dea711015

import Mathlib
import Definitions.hex_3d.hex_f3.Def_E617_Pairs

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable {G}

lemma dg_union {v : V} {A B : Finset V} (h : Disjoint A B) :
    dg G v (A ∪ B) = dg G v A + dg G v B := by
  unfold dg; rw [Finset.sum_union h]

lemma cr_symm (A B : Finset V) : cr G A B = cr G B A := by
  unfold cr dg
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
  simp [G.adj_comm]

lemma cr_union_right {A B C : Finset V} (h : Disjoint B C) :
    cr G A (B ∪ C) = cr G A B + cr G A C := by
  unfold cr; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun a _ => dg_union h)

end Erdos617
end

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma p_not_mem_rest2 (N : Finset V) (p q : V) : p ∉ rest2 N p q := by
  unfold rest2; simp

lemma q_not_mem_rest2 (N : Finset V) (p q : V) : q ∉ rest2 N p q := by
  unfold rest2; simp

end Erdos617
end

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem solution {N : Finset V} {p q : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) :
    cr G (rest2 N p q) N = P G (rest2 N p q) + dg G p (rest2 N p q) + dg G q (rest2 N p q) := by
  have h1 : ({p, q} : Finset V) ∪ rest2 N p q = N := by
    ext x
    by_cases hxp : x = p <;> by_cases hxq : x = q <;> simp_all [rest2]
  have hdis : Disjoint ({p, q} : Finset V) (rest2 N p q) := by
    rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    exact ⟨p_not_mem_rest2 N p q, q_not_mem_rest2 N p q⟩
  set R := rest2 N p q
  have h2 : cr G R N = cr G R ({p, q} ∪ R) := by rw [h1]
  rw [h2, cr_union_right hdis, cr_symm R {p, q}]
  have : cr G ({p, q} : Finset V) R = dg G p R + dg G q R := by
    unfold cr; rw [Finset.sum_insert (by simpa using hpq), Finset.sum_singleton]
  rw [this]; unfold P; ring
