-- Prove2me | solution 1 for GlobalTheory.SigmaAdd.map_gap
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:41:34.610897+00:00
-- url     : https://prove2.me/submissions/7d6e3c6d-5daf-4eae-b692-4db2d83e038e

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_f3.hex_ce.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremOfCubeOfAdditionFormulas
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorSeriesInParameterRescaleOfAlgebraic
import Definitions.hex_a1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarSquareQuotientInModelParameter
import Definitions.hex_0a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GenusOneDatumModelLatticeAlgebraicData
import Definitions.hex_a7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarCubeColumnsModelParameterSeries
import Definitions.hex_51.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MvPowerSeriesThreeEqZeroOfSubstLines
import Definitions.hex_ad.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarAdditionFormulaPadicModelParameter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.SigmaAdd
open PowerSeries
theorem solution {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (s T : PowerSeries R) :
    MvPowerSeries.map φ (gap s T (MvPowerSeries.X 0) (MvPowerSeries.X 1) : MvPowerSeries (Fin 3) R) =
      gap (PowerSeries.map φ s) (PowerSeries.map φ T) (MvPowerSeries.X 0) (MvPowerSeries.X 1) := by
  have e : ∀ (a : MvPowerSeries (Fin 3) R), MvPowerSeries.constantCoeff a = 0 → ∀ f : PowerSeries R,
      MvPowerSeries.map φ (subst a f) = subst (MvPowerSeries.map φ a) (PowerSeries.map φ f) :=
    fun a ha f => PowerSeries.map_subst (HasSubst.of_constantCoeff_zero ha) f
  simp only [gap, map_sub, map_mul]
  rw [e _ (by simp), e _ (by simp), e _ (by simp), e _ (by simp), e _ (by simp), e _ (by simp)]
  simp only [map_add, map_sub, MvPowerSeries.map_X]
