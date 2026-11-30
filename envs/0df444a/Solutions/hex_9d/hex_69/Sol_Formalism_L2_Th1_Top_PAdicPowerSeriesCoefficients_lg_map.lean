-- Prove2me | solution 1 for Formalism.L2.Th1.Top.PAdicPowerSeriesCoefficients.lg_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:13:52.64589+00:00
-- url     : https://prove2.me/submissions/c129bd8a-e2a1-4bf9-bfaa-580d675cb199

import Definitions.hex_0c.hex_87.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthShapeOne
import Definitions.hex_d3.hex_7e.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_Joints
import Definitions.hex_25.hex_56.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLevelOfNormHolds
import Definitions.hex_0a.hex_2d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ComplexMultiplicationFieldData
import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_8c.hex_94.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_FirstLevelFromUniversalLaw
import Definitions.hex_0b.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OfClosedInt
import Theorems.hex_03.hex_98.Thm_Formalism_L2_Th1_B_Map_map_psubst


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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq cob UnrOK IsLawOfLog)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.G (unitBall)
open Formalism.L2.Th1.Top.PAdicPowerSeriesCoefficients
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.L2.Th1.Top.PAdicPowerSeriesCoefficients
theorem _root_.solution {τ : Type} {f : MvPowerSeries τ (MaximalUnramifiedExtension l)}
    (h : Formalism.L2.Th1.C.LG (unitBall (MaximalUnramifiedExtension l)) f) :
    Formalism.L2.Th1.C.LG (unitBall ℂ_[l]) (MvPowerSeries.map (MaximalUnramifiedExtension l).subtype f) := by
  refine ⟨?_, fun n => ?_⟩
  · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h.1, map_zero]
  · unfold Formalism.L2.Th1.C.mvExp
    rw [← PowerSeries.map_exp (MaximalUnramifiedExtension l).subtype, ← Formalism.L2.Th1.B.Map.map_psubst (MaximalUnramifiedExtension l).subtype h.1,
      MvPowerSeries.coeff_map]
    exact h.2 n
end Formalism.L2.Th1.Top.PAdicPowerSeriesCoefficients
