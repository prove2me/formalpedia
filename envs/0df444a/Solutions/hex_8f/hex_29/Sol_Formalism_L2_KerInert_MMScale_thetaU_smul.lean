-- Prove2me | solution 1 for Formalism.L2.KerInert.MMScale.thetaU_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T03:57:41.816257+00:00
-- url     : https://prove2.me/submissions/0e7998ad-3ba0-4f66-afb2-dda410f265bf

import Definitions.hex_a8.hex_5a.Def_Formalism_LocalToGlobal_InertKernelTheory_OneCopyTh1S
import Definitions.hex_e4.hex_74.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ReBase
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_44.hex_fb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_RenameBlockSingleVariableSeries
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_af.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_SubstSingleVar
import Definitions.hex_c4.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_ConstantCoeffInVarEqZero
import Definitions.hex_0d.hex_d3.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_CoeffSubstLgFOfDegreeOne
import Definitions.hex_e0.hex_37.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetCounting_ScaledNorms_GcmHostPf
import Definitions.hex_ad.hex_a5.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMScale
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_aa.hex_3a.Thm_Formalism_L2_DIV_C_X_blockFour_smul
import Theorems.hex_c4.hex_9f.Thm_Formalism_L2_DIV_C_X_gcm_alphaQ_scale
import Theorems.hex_6b.hex_8b.Thm_Formalism_L2_DIV_C_X_gcm_dualLat_scale
import Theorems.hex_8c.hex_5c.Thm_Formalism_L2_DIV_C_X_gcm_imgLat_scale
import Theorems.hex_80.hex_8f.Thm_Formalism_L2_DIV_C_X_gcm_kernel4_scale
import Theorems.hex_c7.hex_14.Thm_Formalism_L2_DIV_C_X_gcm_matH_scale
import Theorems.hex_ba.hex_34.Thm_Formalism_L2_DIV_C_X_gcm_mem_map_smul
import Theorems.hex_d4.hex_31.Thm_Formalism_L2_DIV_C_X_gcm_opU_scale
import Theorems.hex_b6.hex_ff.Thm_Formalism_L2_DIV_C_X_gcm_relIdx_map_smul
import Theorems.hex_3e.hex_8e.Thm_Formalism_L2_DIV_C_X_gcm_scalePair_scalePair
import Theorems.hex_fd.hex_8d.Thm_Formalism_L2_DIV_C_X_gcm_stdH_scale
import Theorems.hex_92.hex_10.Thm_Formalism_L2_DIV_C_X_gcm_stdLat_scale
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_6d.hex_cc.Thm_Formalism_L2_Th1_B_Add1_constantCoeff_inVar_eq_zero
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_f1.hex_ce.Thm_Formalism_L2_Th1_D_Pair_constantCoeff_inVar_eq_zero
import Theorems.hex_80.hex_b4.Thm_Formalism_L2_Th1_E_CompatibleChartOperations_constantCoeff_inVar_eq_zero
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_fc.hex_9e.Thm_Formalism_L2_Th1_F_Universal_IsU_congr
import Theorems.hex_63.hex_77.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_cc_lin
import Theorems.hex_80.hex_e6.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_map_linSubst
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_5d.hex_dc.Thm_Formalism_L2_Th1_H_taylorMvComp
import Theorems.hex_bb.hex_bc.Thm_Formalism_LT_LTL_cc_lin
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_fc.hex_e3.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.L2.KerInert.MMScale
open NumberField Formalism.BasicNotions Formalism.L2.Ker Classical
open Formalism.InvariantFactorPaths.G7 (at1)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.H (CmOK cmL matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom IsSelfDual StdData Th alphaQ kernel4 tens4)
open Formalism.L2.DIV.C.X (gcm_mem_map_smul gcm_relIdx_map_smul gcm_opU_scale gcm_alphaQ_scale gcm_dualLat_scale gcm_matH_scale
  blockFour_smul gcm_stdH_scale gcm_stdLat_scale gcm_imgLat_scale gcm_scalePair_scalePair gcm_kernel4_scale)
namespace Formalism.L2.KerInert.MMScale
theorem _root_.solution {K : Type} [Field K] (ι : ℂ →+* K) {lg : PowerSeries K}
    (hlg : PowerSeries.constantCoeff lg = 0) {n : Type} [Fintype n] [DecidableEq n] (B' : Matrix n n K)
    (s : ℂ) (G : (n → ℂ) → ℂ) (hG : AnalyticAt ℂ G 0) :
    Formalism.L2.Th1.H.thetaU ι lg B' (fun z => G (s • z)) =
      MvPowerSeries.subst (fun i => ∑ j, MvPowerSeries.C (ι s * B' i j) * (at1 j lg : MvPowerSeries n K))
        (MvPowerSeries.map ι (Formalism.L2.Th1.H.taylorMv G)) := by
  have ha : MvPowerSeries.HasSubst (fun i => ∑ j, MvPowerSeries.C (B' i j) * (at1 j lg : MvPowerSeries n K)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i =>
      Formalism.L2.Th1.H.FormalGroupLawNegation.cc_lin (B' i) fun j => Formalism.L2.Th1.E.CompatibleChartOperations.constantCoeff_inVar_eq_zero j hlg
  have hb : MvPowerSeries.HasSubst (fun i => ∑ j, MvPowerSeries.C (((Matrix.diagonal fun _ : n => s).map ι) i j) *
      (MvPowerSeries.X j : MvPowerSeries n K)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i =>
      Formalism.L2.Th1.H.FormalGroupLawNegation.cc_lin _ fun j => MvPowerSeries.constantCoeff_X _
  have hmv : (fun z : n → ℂ => G (s • z)) = fun w => G ((Matrix.diagonal fun _ : n => s).mulVec w) := by
    funext w
    congr 1
    funext i
    rw [Matrix.mulVec_diagonal]
    rfl
  unfold Formalism.L2.Th1.H.thetaU
  rw [hmv, Formalism.L2.Th1.H.taylorMvComp n n _ G hG, Formalism.L2.Th1.H.FormalGroupLawNegation.map_linSubst]
  unfold Formalism.L2.Th1.H.linSubst
  rw [MvPowerSeries.subst_comp_subst_apply hb ha]
  congr 1
  funext i
  rw [← MvPowerSeries.coe_substAlgHom ha, map_sum, Finset.sum_eq_single i]
  · rw [map_mul, MvPowerSeries.coe_substAlgHom ha, MvPowerSeries.subst_C, MvPowerSeries.subst_X ha, Matrix.map_apply,
      Matrix.diagonal_apply_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← map_mul]
  · intro j _ hj
    rw [Matrix.map_apply, Matrix.diagonal_apply_ne _ (Ne.symm hj), map_zero, map_zero, zero_mul, map_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi
end Formalism.L2.KerInert.MMScale
