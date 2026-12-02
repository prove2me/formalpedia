-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.residueConst_p1_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:19:03.990364+00:00
-- url     : https://prove2.me/submissions/ec6f22aa-3130-4de1-9ffe-25427e7768e0

import Definitions.hex_b9.hex_bf.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_IsUnitOfResidueConstNeZero

set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.N.FrobeniusPowerSeries PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] {l : ℕ} [Fact l.Prime]

theorem solution (P : PhiData O l) : residueConst (P.p 1) = 0 := by
  have hl : IsLocalRing.residue O (l : O) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr P.hl
  have hl' : (l : IsLocalRing.ResidueField O) = 0 := by simpa using hl
  have h := congrArg residueConst P.hφ0
  have hc : P.φ (C (l : O)) = C (l : O) := by
    simpa only [PowerSeries.algebraMap_eq] using P.φ.commutes (l : O)
  simp only [map_sub, hc, map_mul] at h
  simp [residueConst, hl', PhiData.p] at h ⊢
  exact h

#print axioms solution
