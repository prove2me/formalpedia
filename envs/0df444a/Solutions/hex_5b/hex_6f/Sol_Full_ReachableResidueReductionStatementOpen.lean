-- Prove2me | solution 1 for Full.ReachableResidueReductionStatementOpen
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T12:22:20.098284+00:00
-- url     : https://prove2.me/submissions/94d4e0d0-c26e-471b-b224-ca5d6bc677f7

import Definitions.hex_1c.hex_41.Def_ReachableResidueReductionOnSupport

theorem solution : Full.ReachableResidueReductionStatement := by
  intro n W A weights d m acceptM _hd _hm _hdm hconsistent e
  by_cases hreachable : Full.reachableExponent A e
  · have hequiv : Full.reducedAccepts A weights d m acceptM (Full.weightedResidue weights d e) ↔
        Full.residueAccepts weights acceptM e := by
      constructor
      · rintro ⟨f, hf, hres, haccept⟩
        exact (hconsistent f e hf hreachable hres).mp haccept
      · intro haccept
        exact ⟨e, hreachable, rfl, haccept⟩
    unfold Full.filteredFormalCoefficient
    by_cases haccept : Full.residueAccepts weights acceptM e
    · rw [if_pos haccept, if_pos (hequiv.mpr haccept)]
    · rw [if_neg haccept, if_neg (fun h => haccept (hequiv.mp h))]
  · have hzero : Full.formalCoefficient A e = 0 := by
      unfold Full.formalCoefficient
      apply Finset.sum_eq_zero
      intro p _
      by_cases hpath : Full.isSourceSinkPath A p
      · have hpzero : Full.pathCoefficientAt A p e = 0 := by
          by_contra hne
          exact hreachable ⟨p, hpath, hne⟩
        simp [hpath, hpzero]
      · simp [hpath]
    unfold Full.filteredFormalCoefficient
    simp [hzero]

