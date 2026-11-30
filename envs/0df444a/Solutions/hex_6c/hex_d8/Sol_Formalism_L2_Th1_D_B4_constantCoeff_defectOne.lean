-- Prove2me | solution 1 for Formalism.L2.Th1.D.B4.constantCoeff_defectOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T10:27:26.264084+00:00
-- url     : https://prove2.me/submissions/214a09e2-beb9-4d47-96ee-931f529a2db9

import Definitions.hex_4d.hex_a2.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_LetterShift
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_90.hex_a1.Def_Formalism_GaussJetBounds_GaussJetProofs_Transfer
import Definitions.hex_d6.hex_d9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_BiextensionHypothesesOfConditions
import Theorems.hex_20.hex_6e.Thm_Formalism_DworkPowerSeriesWeights_Transfer_constantCoeff_substOne
import Theorems.hex_6b.hex_d9.Thm_Formalism_DworkPowerSeriesWeights_Transfer_constantCoeff_substTwo
import Theorems.hex_f1.hex_4e.Thm_Formalism_DworkPowerSeriesWeights_Transfer_constantCoeff_substZero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral mvExp torus BHyp NoLowBidegree letterLog de1 de2 s0 s1 s2 s1' s2' V2 degE)
open Formalism.InvariantFactorPaths.G7 (Simeq DivAB UnrOK IsLawOfLog)
open MvPowerSeries (subst HasSubst constantCoeff)
open B4
open Formalism.L2.Th1.D.B4
variable {K : Type} [Field K] {τ τ' : Type}
variable {d : ℕ} [NeZero d]
namespace Formalism.L2.Th1.D.B4
theorem _root_.solution {be : MvPowerSeries (ZMod d) K} (h : constantCoeff be = 0) :
    constantCoeff (de1 be) = 0 := by
  unfold de1
  rw [map_sub, map_sub,
    MvPowerSeries.constantCoeff_subst_eq_zero
      (MvPowerSeries.hasSubst_of_constantCoeff_zero Formalism.DworkPowerSeriesWeights.Transfer.constantCoeff_substOne)
      Formalism.DworkPowerSeriesWeights.Transfer.constantCoeff_substOne h,
    MvPowerSeries.constantCoeff_subst_eq_zero
      (MvPowerSeries.hasSubst_of_constantCoeff_zero Formalism.DworkPowerSeriesWeights.Transfer.constantCoeff_substZero)
      Formalism.DworkPowerSeriesWeights.Transfer.constantCoeff_substZero h,
    MvPowerSeries.constantCoeff_subst_eq_zero
      (MvPowerSeries.hasSubst_of_constantCoeff_zero Formalism.DworkPowerSeriesWeights.Transfer.constantCoeff_substTwo)
      Formalism.DworkPowerSeriesWeights.Transfer.constantCoeff_substTwo h]
  simp
end Formalism.L2.Th1.D.B4
