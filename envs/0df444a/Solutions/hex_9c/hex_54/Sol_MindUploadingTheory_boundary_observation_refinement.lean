-- Prove2me | solution 1 for MindUploadingTheory.boundary_observation_refinement
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T21:18:34.841499+00:00
-- url     : https://prove2.me/submissions/ec379759-ff29-4944-8325-cb71c3b43c79

import Definitions.hex_c2.hex_37.Def_MUT_PreservationBoundary
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open MindUploadingTheory

theorem solution
    {B Q W O A : Type} [Fintype W] [Fintype O] [Fintype A] [Nonempty A]
    (m : MUTBoundaryModel B Q W O A)
    (hp : ∀ q, IsFiniteLaw (m.mass q))
    (hl : ∀ q w a, 0 ≤ m.loss q w a)
    (b c : B) (forget : O → O)
    (hobs : ∀ w, m.observe b w = forget (m.observe c w)) (q : Q) :
    mutBoundaryBayes m c q ≤ mutBoundaryBayes m b q := by
  unfold mutBoundaryBayes
  have bdd : BddBelow (Set.range (mutBoundaryExpected m c q)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨d, rfl⟩
    unfold mutBoundaryExpected
    exact Finset.sum_nonneg (fun w _ => mul_nonneg ((hp q).1 w) (hl q w _))
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨d, rfl⟩
  have e : mutBoundaryExpected m b q d = mutBoundaryExpected m c q (d ∘ forget) := by
    unfold mutBoundaryExpected
    apply Finset.sum_congr rfl
    intro w _
    rw [hobs w]; rfl
  rw [e]
  exact csInf_le bdd ⟨_, rfl⟩


