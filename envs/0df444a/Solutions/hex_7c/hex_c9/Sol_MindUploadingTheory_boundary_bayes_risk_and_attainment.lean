-- Prove2me | solution 1 for MindUploadingTheory.boundary_bayes_risk_and_attainment
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T21:20:02.90181+00:00
-- url     : https://prove2.me/submissions/12fc57e9-b5c0-43e8-b342-f340dd7cbff1

import Definitions.hex_c2.hex_37.Def_MUT_PreservationBoundary
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Finset
open MindUploadingTheory

theorem solution
    {B Q W O A : Type} [Fintype W] [Fintype O] [Fintype A]
    [Nonempty A] [DecidableEq O]
    (m : MUTBoundaryModel B Q W O A)
    (hp : ∀ q, IsFiniteLaw (m.mass q))
    (hl : ∀ q w a, 0 ≤ m.loss q w a) (b : B) (q : Q) :
    mutBoundaryBayes m b q = mutBoundaryCellRisk m b q ∧
      ∃ d : O → A, mutBoundaryExpected m b q d = mutBoundaryCellRisk m b q ∧
        ∀ d' : O → A, mutBoundaryExpected m b q d ≤ mutBoundaryExpected m b q d' := by
  classical
  have L1 : ∀ b q (d : O → A), mutBoundaryExpected m b q d = ∑ o, mutBoundaryCell m b q o (d o) := by
    intro b q d
    unfold mutBoundaryExpected mutBoundaryCell
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    simp
  have L2 : ∀ b q o, ∃ a, mutBoundaryCell m b q o a = sInf (Set.range (mutBoundaryCell m b q o)) ∧
      ∀ a', sInf (Set.range (mutBoundaryCell m b q o)) ≤ mutBoundaryCell m b q o a' := by
    intro b q o
    obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ (mutBoundaryCell m b q o) Finset.univ_nonempty
    have bdd : BddBelow (Set.range (mutBoundaryCell m b q o)) := (Set.finite_range _).bddBelow
    refine ⟨a, le_antisymm (le_csInf (Set.range_nonempty _) ?_) (csInf_le bdd ⟨a, rfl⟩), fun a' => csInf_le bdd ⟨a', rfl⟩⟩
    rintro _ ⟨a', rfl⟩; exact ha a' (Finset.mem_univ _)
  choose dstar hd1 hd2 using L2
  have Ed : ∀ b q, mutBoundaryExpected m b q (dstar b q) = mutBoundaryCellRisk m b q := by
    intro b q; rw [L1]; unfold mutBoundaryCellRisk
    exact Finset.sum_congr rfl (fun o _ => hd1 b q o)
  have Ege : ∀ b q d, mutBoundaryCellRisk m b q ≤ mutBoundaryExpected m b q d := by
    intro b q d; rw [L1]; unfold mutBoundaryCellRisk
    exact Finset.sum_le_sum (fun o _ => hd2 b q o (d o))
  have L3 : ∀ b q, mutBoundaryBayes m b q = mutBoundaryCellRisk m b q := by
    intro b q
    unfold mutBoundaryBayes
    apply le_antisymm
    · rw [← Ed b q]
      exact csInf_le ⟨mutBoundaryCellRisk m b q, by rintro _ ⟨d, rfl⟩; exact Ege b q d⟩ ⟨_, rfl⟩
    · apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨d, rfl⟩; exact Ege b q d
  refine ⟨L3 b q, dstar b q, Ed b q, fun d' => (Ed b q).trans_le (Ege b q d')⟩


