-- Prove2me | solution 1 for GlobalTheory.TangentIndep.constantCoeff_formalGroupLawCoboundaryOne
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:06:26.224732+00:00
-- url     : https://prove2.me/submissions/670a511c-e88e-4e49-b5cb-663487e4459c

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_3e.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupDualTangentLinearKillsIntegral
import Definitions.hex_07.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfIntegers
import Definitions.hex_95.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstFormalGroupLawNatMultipleEqCoboundarySum
import Definitions.hex_a1.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPowerSeriesFamilyToFractionsFormalGroupLawNat
import Definitions.hex_b5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapAlgebraMapPowerSeriesEvalTwoGroups
import Definitions.hex_fd.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffSubstOfForallConstantCoeffZero
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffPowerSeriesEvalTwoGroupsMemIdeal
import Definitions.hex_4c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvMemIdealSmulAddP
import Definitions.hex_cd.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstEqZeroOfDegree
import Definitions.hex_56.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualBasisCoordMemMaximalIdealOfForallApply
import Definitions.hex_41.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentCoordsNonunit
import Theorems.hex_81.hex_1e.Thm_GlobalTheory_TangentIndep_constantCoeff_subst_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TangentIndep
theorem solution (R : Type) [CommRing R] (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R)
    (hμ : ∀ i, constantCoeff (μ i) = 0) (g : MvPowerSeries (Fin d) R) :
    constantCoeff (cob1 μ g) = - constantCoeff g := by
  simp only [cob1, inL, inR, map_sub]
  rw [constantCoeff_subst_eq R _ _ _ hμ, constantCoeff_subst_eq R _ _ _ (fun _ => constantCoeff_X _), constantCoeff_subst_eq R _ _ _ (fun _ => constantCoeff_X _)]
  ring
