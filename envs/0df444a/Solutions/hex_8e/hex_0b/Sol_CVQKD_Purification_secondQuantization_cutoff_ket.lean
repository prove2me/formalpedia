-- Prove2me | solution 1 for CVQKD.Purification.secondQuantization_cutoff_ket
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:32.007956+00:00
-- url     : https://prove2.me/submissions/1d28f9e3-435a-4d91-beaf-12b1b8d8b2bb

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_d2.hex_56.Def_CVQKD_Purification_CutoffAction
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
open CVQKD
open CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant Matrix
variable (M : Type*) [Fintype M] [DecidableEq M] (K : ℕ)

theorem solution (U : Matrix.unitaryGroup M ℂ) (b : CutoffIndex M K) :
    secondQuantization U (occupationKet b.val) =
      ∑ a : CutoffIndex M K, cutoffUnitary M K U a b • occupationKet a.val := by
  have h := cutoffAction_intertwines M K U (EuclideanSpace.basisFun (CutoffIndex M K) ℂ b)
  rw [cutoffInclude_basis] at h
  rw [← h, cutoffInclude_eq_sum]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  change secondQuantization U (cutoffInclude M K
    (EuclideanSpace.basisFun (CutoffIndex M K) ℂ b)) a.val = _
  rw [cutoffInclude_basis, cutoffUnitary_apply]
