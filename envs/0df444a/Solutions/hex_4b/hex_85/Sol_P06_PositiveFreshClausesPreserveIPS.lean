-- Prove2me | solution 1 for P06_PositiveFreshClausesPreserveIPS
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T19:39:54.625703+00:00
-- url     : https://prove2.me/submissions/b70c2550-02c0-45d4-8b12-98368e5f2ec3

import Definitions.hex_49.hex_71.Def_P06_PositiveFreshIPSModel
import Theorems.hex_c1.hex_cb.Thm_P06_InertPaddingPreservesIPSDegree

noncomputable section
namespace PositivePaddingIPS
open InertIPS
theorem clause_inert {Old Fresh : Type*} (clause : List (Sum Old Fresh))
    (h : ∃ fresh, Sum.inr fresh ∈ clause) : freshOne (clausePoly clause) = 0 := by
  obtain ⟨j, hj⟩ := h
  induction clause with
  | nil => simp at hj
  | cons x xs ih =>
    rcases List.mem_cons.mp hj with he | ht
    · subst x
      simp [clausePoly, freshOne]
    · have htail := ih ht
      simp only [clausePoly, List.map_cons, List.prod_cons, freshOne, map_mul] at htail ⊢
      rw [htail]
      simp

theorem padding_lemmas {Old Fresh I : Type*} (old : I → Poly Old)
    (clauses : List (List (Sum Old Fresh))) (hc : FreshCovered clauses) :
    let added : Fin clauses.length → Poly (Sum Old Fresh) := fun i => clausePoly (clauses.get i)
    ((∃ C : Poly (Sum Old I), semanticCert old C) ↔
      ∃ C : Poly (Sum (Sum Old Fresh) (Sum I (Fin clauses.length))),
        semanticCert (extendedSources old added) C) ∧
    ∀ (hold : ∃ C : Poly (Sum Old I), semanticCert old C)
      (hnew : ∃ C : Poly (Sum (Sum Old Fresh) (Sum I (Fin clauses.length))),
        semanticCert (extendedSources old added) C),
      minimumSemanticDegree old hold =
        minimumSemanticDegree (extendedSources old added) hnew := by
  apply P06_InertPaddingPreservesIPSDegree
  intro j
  exact clause_inert _ (hc _ (List.get_mem clauses j))

end PositivePaddingIPS

theorem solution {Old Fresh I : Type*}
    (old : I → InertIPS.Poly Old) (clauses : List (List (Sum Old Fresh)))
    (hc : PositivePaddingIPS.FreshCovered clauses) :
    let added : Fin clauses.length → InertIPS.Poly (Sum Old Fresh) :=
      fun i => PositivePaddingIPS.clausePoly (clauses.get i)
    ((∃ C : InertIPS.Poly (Sum Old I), InertIPS.semanticCert old C) ↔
      ∃ C : InertIPS.Poly (Sum (Sum Old Fresh) (Sum I (Fin clauses.length))),
        InertIPS.semanticCert (InertIPS.extendedSources old added) C) ∧
    ∀ (hold : ∃ C : InertIPS.Poly (Sum Old I), InertIPS.semanticCert old C)
      (hnew : ∃ C : InertIPS.Poly (Sum (Sum Old Fresh) (Sum I (Fin clauses.length))),
        InertIPS.semanticCert (InertIPS.extendedSources old added) C),
      InertIPS.minimumSemanticDegree old hold =
        InertIPS.minimumSemanticDegree (InertIPS.extendedSources old added) hnew := by
  exact PositivePaddingIPS.padding_lemmas old clauses hc

#print axioms solution
