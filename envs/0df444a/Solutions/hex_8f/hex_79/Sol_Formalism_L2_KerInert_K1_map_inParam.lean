-- Prove2me | solution 1 for Formalism.L2.KerInert.K1.map_inParam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:26:21.06508+00:00
-- url     : https://prove2.me/submissions/db33c1fa-3901-4542-a6f8-0de3b454efd5

import Definitions.hex_8d.hex_42.Def_Formalism_LocalToGlobal_InertKernelTheory_FirstKernelGeneratorOfOrthogonal
import Definitions.hex_5e.hex_cf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpSeries
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_d2.hex_fe.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LogarithmEquivalence
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_b9.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ConstantCoeffFormalSum
import Theorems.hex_12.hex_b3.Thm_Formalism_L2_KerInert_K1_hasSubst_log
import Theorems.hex_02.hex_73.Thm_Formalism_L2_KerInert_K1_map_logF
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_fc.hex_9e.Thm_Formalism_L2_Th1_F_Universal_IsU_congr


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
theorem _root_.solution {σ : Type} [Finite σ] (g : MvPowerSeries σ (K0 l)) :
    MvPowerSeries.map (k0ToC l) (inParam l g) =
      MvPowerSeries.subst (fun i => at1 i lgC) (MvPowerSeries.map (k0ToC l) g) := by
  unfold inParam
  rw [MvPowerSeries.map_subst hasSubst_log]
  congr 1
  funext i
  rw [PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero (MvPowerSeries.constantCoeff_X i)), map_logF,
    MvPowerSeries.map_X]
  rfl
end Formalism.L2.KerInert.K1
