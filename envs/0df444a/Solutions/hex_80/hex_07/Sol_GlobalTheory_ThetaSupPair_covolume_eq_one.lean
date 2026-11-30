-- Prove2me | solution 1 for GlobalTheory.ThetaSupPair.covolume_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:29:09.651682+00:00
-- url     : https://prove2.me/submissions/1c3020bd-5ee4-4da8-bdd9-a523199e2037

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_5e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsLinearIndependentNormLeSuccMin
import Definitions.hex_fa.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralLeOfDisjointTranslates
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLattice
import Definitions.hex_2a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationDenominatorsAndHostFieldSizes
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_a0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SupLeEuclidean
import Theorems.hex_6d.hex_1a.Thm_Formalism_HermitianLatticesTheory_dualLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaSupPair
open MeasureTheory
namespace GlobalTheory.ThetaSupPair
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (J : E ≃ₗᵢ[ℝ] E)
    (h : ∀ y, y ∈ GlobalTheory.dualLattice L ↔ J y ∈ L) : ZLattice.covolume L = 1 := by
  have h1 := GlobalTheory.covolume_mul_covolume_dualLattice L
  have h2 := ZLattice.covolume_comap L volume volume (e := J.toContinuousLinearEquiv)
    J.measurePreserving
  have h3 : GlobalTheory.dualLattice L = ZLattice.comap ℝ L J.toContinuousLinearEquiv.toLinearMap := by
    ext y
    rw [h]
    rfl
  rw [h3, h2] at h1
  have hp := ZLattice.covolume_pos L volume
  nlinarith
end GlobalTheory.ThetaSupPair
