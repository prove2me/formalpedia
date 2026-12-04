-- Prove2me | solution 1 for Formalism.L2.KerInert.K1.param_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T17:39:26.50265+00:00
-- url     : https://prove2.me/submissions/1c5d0546-e63a-4460-b09d-d7b050c289bc

import Definitions.hex_8d.hex_42.Def_Formalism_LocalToGlobal_InertKernelTheory_FirstKernelGeneratorOfOrthogonal
import Definitions.hex_5e.hex_cf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpSeries
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_d2.hex_fe.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LogarithmEquivalence
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_b9.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ConstantCoeffFormalSum
import Theorems.hex_ab.hex_f2.Thm_Formalism_L2_KerInert_K1_subst_single_var
import Theorems.hex_7c.hex_4c.Thm_Formalism_L2_KerInert_K1_constantCoeff_inVar_eq_zero
import Theorems.hex_5a.hex_4d.Thm_Formalism_L2_KerInert_K1_hasSubst_single_var_log
import Theorems.hex_b8.hex_22.Thm_Formalism_L2_KerInert_K1_hasSubst_renS
import Theorems.hex_ed.hex_f3.Thm_Formalism_L2_KerInert_K1_cc_hypCoord
import Theorems.hex_91.hex_b1.Thm_Formalism_L2_KerInert_K1_coord
import Theorems.hex_2e.hex_67.Thm_Formalism_L2_KerInert_K1_hasSubst_hypLin
import Theorems.hex_58.hex_33.Thm_Formalism_L2_KerInert_K1_hasSubst_hypCoord
import Theorems.hex_4a.hex_76.Thm_Formalism_InvariantFactorPaths_G7_CoboundarySeries_subst_single_var
import Theorems.hex_6e.hex_2e.Thm_Formalism_InvariantFactorPaths_G7_FormalGroupLaws_subst_single_var
import Theorems.hex_ab.hex_f6.Thm_Formalism_InvariantFactorPaths_G7_FrobeniusSubstitution_subst_single_var
import Theorems.hex_6d.hex_cc.Thm_Formalism_L2_Th1_B_Add1_constantCoeff_inVar_eq_zero
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_f1.hex_ce.Thm_Formalism_L2_Th1_D_Pair_constantCoeff_inVar_eq_zero
import Theorems.hex_bb.hex_94.Thm_Formalism_L2_Th1_D_Pair_subst_single_var
import Theorems.hex_3d.hex_97.Thm_Formalism_L2_Th1_D_TorusDerivation_subst_single_var
import Theorems.hex_80.hex_b4.Thm_Formalism_L2_Th1_E_CompatibleChartOperations_constantCoeff_inVar_eq_zero
import Theorems.hex_96.hex_31.Thm_Formalism_L2_Th1_E_JetIntegrality_subst_single_var
import Theorems.hex_2e.hex_09.Thm_Formalism_L2_Th1_F_Cm1_coord
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_fc.hex_9e.Thm_Formalism_L2_Th1_F_Universal_IsU_congr
import Theorems.hex_15.hex_dd.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_subst_single_var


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
variable {ι n : Type} [Fintype ι] [Fintype n]
namespace Formalism.L2.KerInert.K1
theorem _root_.solution (hl : 2 ≤ l) (f f' : ι → n → MaximalUnramifiedExtension l) (Θ : MvPowerSeries n ℂ_[l]) :
    MvPowerSeries.subst (fun v => (at1 v lgC : MvPowerSeries (ι ⊕ ι) ℂ_[l])) (MvPowerSeries.subst (hypLin l f f') Θ) =
      MvPowerSeries.subst sideVariable (inHyp l (ext1 f) (ext1 f') (MvPowerSeries.subst (fun i => at1 i lgC) Θ)) := by
  have h2 : MvPowerSeries.HasSubst (fun s : n => MvPowerSeries.subst
      (Formalism.L2.Th1.E.hypCoord lgC (expF ℂ_[l] l) (MaximalUnramifiedExtension l).subtype (ext1 f) (ext1 f')) (at1 s lgC)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s =>
      MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_hypCoord hl f f') (cc_hypCoord hl f f') (constantCoeff_inVar_eq_zero s)
  unfold inHyp
  rw [MvPowerSeries.subst_comp_subst_apply (hasSubst_hypLin f f') hasSubst_single_var_log,
    MvPowerSeries.subst_comp_subst_apply hasSubst_single_var_log (hasSubst_hypCoord hl f f'),
    MvPowerSeries.subst_comp_subst_apply h2 hasSubst_renS]
  congr 1
  funext i
  rw [show (at1 i lgC : MvPowerSeries n ℂ_[l]) = PowerSeries.subst (MvPowerSeries.X i) lgC from rfl,
    subst_single_var (hasSubst_hypCoord hl f f') i, coord hl f f' i]
end Formalism.L2.KerInert.K1
