-- Prove2me | solution 1 for Formalism.L2.KerInert.K1.integral_renS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:54:26.77568+00:00
-- url     : https://prove2.me/submissions/43ac2bd9-e2c8-4f05-b9ae-4a6d9bb2ee6f

import Definitions.hex_8d.hex_42.Def_Formalism_LocalToGlobal_InertKernelTheory_FirstKernelGeneratorOfOrthogonal
import Definitions.hex_5e.hex_cf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpSeries
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_d2.hex_fe.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LogarithmEquivalence
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_b9.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ConstantCoeffFormalSum
import Theorems.hex_3f.hex_27.Thm_Formalism_L2_KerInert_K1_integral_X
import Theorems.hex_26.hex_99.Thm_Formalism_ELL_FormalGroupPointsHom_integral_X
import Theorems.hex_ab.hex_f8.Thm_Formalism_FG_FormalGroupCoefficients_integral_X
import Theorems.hex_87.hex_49.Thm_Formalism_InvariantFactorPaths_G7_FormalGroupLawNegation_integral_X
import Theorems.hex_43.hex_1f.Thm_Formalism_InvariantFactorPaths_G7_FrobeniusSubstitution_integral_X
import Theorems.hex_67.hex_93.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_integral_X
import Theorems.hex_4f.hex_f6.Thm_Formalism_InvariantFactorPaths_G7_TwoS_integral_X
import Theorems.hex_e5.hex_0d.Thm_Formalism_L2_Th1_B_Jets_integral_X
import Theorems.hex_25.hex_f8.Thm_Formalism_L2_Th1_D_FormalExponential_integral_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.K1
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.Th1.D Formalism.L2.Th1.Top
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF cob UnrOK IsLawOfLog at1)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.G.Pend (k0ToC wittFractionAlgebraCp OcC)
variable {l : ℕ} [Fact l.Prime]
variable {l : ℕ} [Fact l.Prime]
local notation "lgC" => lgF ℂ_[l] l
namespace Formalism.L2.KerInert.K1
theorem _root_.solution {ι : Type} (w : Bool × E1 ι) : Integral (sideVariable (l := l) w) := by
  unfold sideVariable; split_ifs
  · exact integral_X _
  · exact integral_X _
end Formalism.L2.KerInert.K1
