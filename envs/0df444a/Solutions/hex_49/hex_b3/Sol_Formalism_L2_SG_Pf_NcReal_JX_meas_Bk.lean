-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.meas_Bk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:51:06.550573+00:00
-- url     : https://prove2.me/submissions/bfbc8b05-8950-4d2d-9dcc-b15a07947ded

import Mathlib
import Definitions.hex_cc.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKS
import Definitions.hex_5f.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKL
import Theorems.hex_6b.hex_5f.Thm_Formalism_L2_SG_Pf_NcReal_JX_chart_difference_formula
import Theorems.hex_62.hex_25.Thm_Formalism_L2_SG_Pf_NcReal_JX_cont_shG
import Theorems.hex_c0.hex_50.Thm_Formalism_L2_SG_Pf_NcReal_JX_meas_chAt
import Theorems.hex_e8.hex_6a.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_add
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mul
import Theorems.hex_4b.hex_d6.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sub
import Theorems.hex_e0.hex_d0.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_add
import Theorems.hex_05.hex_be.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_const_smul
import Theorems.hex_b8.hex_10.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sub
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_bd.hex_54.Thm_Formalism_MainNotions_BridgeCSB_Fil_sub
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_45.hex_b8.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_SUk_mul
import Theorems.hex_e0.hex_c6.Thm_Formalism_MainNotions_InterlacingSignCuts_IsPolyG_add
import Theorems.hex_9b.hex_1b.Thm_Formalism_MainNotions_InterlacingSignCuts_IsPolyG_sub
import Theorems.hex_82.hex_76.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_add
import Theorems.hex_95.hex_e6.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_mul
import Theorems.hex_f5.hex_1e.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_add
import Theorems.hex_0f.hex_73.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_mul
import Theorems.hex_09.hex_11.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_add
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_a5.hex_ad.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_add
import Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_d4.hex_d4.Thm_P2M_Formalism_MainNotions_BridgeLemma__frPos_mul_46e16208f155
import Theorems.hex_f0.hex_3b.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_sub_cd1a92595a42
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_42.hex_80.Thm_P2M_ReciprocityTheory_Gal_ContAction_comp__44f330b68efd
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_89.hex_58.Thm_WlocSk_NB_continuous_cB
import Theorems.hex_51.hex_c5.Thm_WlocSk_NB_continuous_cE
import Theorems.hex_be.hex_02.Thm_WlocSk_NB_continuous_cF
import Theorems.hex_e0.hex_06.Thm_WlocSk_NB_continuous_cK
import Theorems.hex_0a.hex_b1.Thm_WlocSk_NB_continuous_nilpotent_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField Formalism.BasicNotions
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf
  Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {r k : ℕ}
variable {ι : Type}
set_option maxHeartbeats 800000
namespace Formalism.L2.SG.Pf.NcReal.JX
theorem _root_.solution (T : ℝ) (p : CBlk r) :
    Measurable (fun z : (∀ q : CBlk r, CSpc ι k q) × (∀ q : CBlk r, CSpc ι k q) => Bk T p z.1 z.2) := by
  haveI : SecondCountableTopology ((WlocSk.NB.CI k r → ℂ) × (Fin r → ℝ)) := inferInstance
  haveI : OpensMeasurableSpace (((WlocSk.NB.CI k r → ℂ) × (Fin r → ℝ)) × ((WlocSk.NB.CI k r → ℂ) × (Fin r → ℝ))) :=
    inferInstance
  have hφ : Continuous fun cc : ((WlocSk.NB.CI k r → ℂ) × (Fin r → ℝ)) × ((WlocSk.NB.CI k r → ℂ) × (Fin r → ℝ)) =>
      ((WlocSk.NB.phi0 cc.1.1 cc.1.2 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ), cc.2.1) :=
    (WlocSk.NB.continuous_nilpotent_chart.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)
  have hmc : ∀ v : ι, Measurable fun z : (∀ q : CBlk r, CSpc ι k q) × (∀ q : CBlk r, CSpc ι k q) =>
      (chAt T z.1 v, chAt T z.2 v) := fun v =>
    ((meas_chAt T v).comp measurable_fst).prodMk ((meas_chAt T v).comp measurable_snd)
  have hG : ∀ (i : WlocSk.NB.CI k r) (v : ι), Measurable fun z : (∀ q : CBlk r, CSpc ι k q) × (∀ q : CBlk r, CSpc ι k q) =>
      WlocSk.NB.shG (ph0 (chAt T z.1 v)) (chAt T z.2 v).1 i := fun i v => by
    have hc : Continuous fun cc : ((WlocSk.NB.CI k r → ℂ) × (Fin r → ℝ)) × ((WlocSk.NB.CI k r → ℂ) × (Fin r → ℝ)) =>
        WlocSk.NB.shG (ph0 cc.1) cc.2.1 i := (cont_shG i).comp hφ
    exact Measurable.comp (g := fun cc : ((WlocSk.NB.CI k r → ℂ) × (Fin r → ℝ)) × ((WlocSk.NB.CI k r → ℂ) × (Fin r → ℝ)) =>
        WlocSk.NB.shG (ph0 cc.1) cc.2.1 i) (f := fun z : (∀ q : CBlk r, CSpc ι k q) × (∀ q : CBlk r, CSpc ι k q) =>
        (chAt T z.1 v, chAt T z.2 v)) hc.measurable (hmc v)
  have hH : ∀ (a : Fin r) (v : ι), Measurable fun z : (∀ q : CBlk r, CSpc ι k q) × (∀ q : CBlk r, CSpc ι k q) =>
      WlocSk.NB.shH (ph0 (chAt T z.1 v)) (chAt T z.2 v).1 a := fun a v => by
    have hcM : Continuous fun t : (WlocSk.NB.CI k r → ℂ) × (Fin r → ℝ) => WlocSk.NB.cM t.1 t.2 := by
      have hE := WlocSk.NB.continuous_cE.comp (continuous_fst (X := WlocSk.NB.CI k r → ℂ) (Y := Fin r → ℝ))
      exact WlocSk.NB.continuous_cK.sub
        (((hE.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hE).const_smul (1 / 2 : ℂ))
    have hd : Continuous fun cc : ((WlocSk.NB.CI k r → ℂ) × (Fin r → ℝ)) × ((WlocSk.NB.CI k r → ℂ) × (Fin r → ℝ)) =>
        WlocSk.NB.dlt (ph0 cc.1) cc.2.1 := by
      have e : (fun cc : ((WlocSk.NB.CI k r → ℂ) × (Fin r → ℝ)) × ((WlocSk.NB.CI k r → ℂ) × (Fin r → ℝ)) =>
          WlocSk.NB.dlt (ph0 cc.1) cc.2.1) = fun cc =>
          (WlocSk.NB.cF cc.2.1)ᴴ * ((WlocSk.NB.cF cc.1.1)ᴴ * (WlocSk.NB.cB cc.1.1 * WlocSk.NB.cE cc.2.1)) +
            (WlocSk.NB.cF cc.2.1)ᴴ * WlocSk.NB.cM cc.1.1 cc.1.2 * WlocSk.NB.cF cc.2.1 :=
        funext fun cc => chart_difference_formula cc.1.1 cc.2.1 cc.1.2
      rw [e]
      have hy : Continuous fun cc : ((WlocSk.NB.CI k r → ℂ) × (Fin r → ℝ)) × ((WlocSk.NB.CI k r → ℂ) × (Fin r → ℝ)) =>
          cc.2.1 := continuous_fst.comp continuous_snd
      have hx : Continuous fun cc : ((WlocSk.NB.CI k r → ℂ) × (Fin r → ℝ)) × ((WlocSk.NB.CI k r → ℂ) × (Fin r → ℝ)) =>
          cc.1.1 := continuous_fst.comp continuous_fst
      have hFy := WlocSk.NB.continuous_cF.comp' hy
      have hFx := WlocSk.NB.continuous_cF.comp' hx
      have hBx := WlocSk.NB.continuous_cB.comp' hx
      have hEy := WlocSk.NB.continuous_cE.comp' hy
      have hMx := hcM.comp' (continuous_fst (X := (WlocSk.NB.CI k r → ℂ) × (Fin r → ℝ))
        (Y := (WlocSk.NB.CI k r → ℂ) × (Fin r → ℝ)))
      exact (hFy.matrix_conjTranspose.matrix_mul (hFx.matrix_conjTranspose.matrix_mul (hBx.matrix_mul hEy))).add
        ((hFy.matrix_conjTranspose.matrix_mul hMx).matrix_mul hFy)
    have hc : Continuous fun cc : ((WlocSk.NB.CI k r → ℂ) × (Fin r → ℝ)) × ((WlocSk.NB.CI k r → ℂ) × (Fin r → ℝ)) =>
        WlocSk.NB.shH (ph0 cc.1) cc.2.1 a :=
      Complex.continuous_im.comp' (hd.matrix_elem a a)
    exact Measurable.comp (g := fun cc : ((WlocSk.NB.CI k r → ℂ) × (Fin r → ℝ)) × ((WlocSk.NB.CI k r → ℂ) × (Fin r → ℝ)) =>
        WlocSk.NB.shH (ph0 cc.1) cc.2.1 a) (f := fun z : (∀ q : CBlk r, CSpc ι k q) × (∀ q : CBlk r, CSpc ι k q) =>
        (chAt T z.1 v, chAt T z.2 v)) hc.measurable (hmc v)
  rcases p with ((p | b) | (p | a))
  · refine measurable_pi_lambda _ fun v => ?_
    have h2 : Measurable fun z : (∀ q : CBlk r, CSpc ι k q) × (∀ q : CBlk r, CSpc ι k q) =>
        (z.1 (Sum.inl (Sum.inl p)) : ι → ℂ) v :=
      (measurable_pi_apply v).comp ((measurable_pi_apply (Sum.inl (Sum.inl p) : CBlk r)).comp measurable_fst)
    exact (hG _ v).sub h2
  · refine measurable_pi_lambda _ fun v => measurable_pi_lambda _ fun j => ?_
    have h2 : Measurable fun z : (∀ q : CBlk r, CSpc ι k q) × (∀ q : CBlk r, CSpc ι k q) =>
        (z.1 (Sum.inl (Sum.inr b)) : ι → Fin (k + 1) → ℂ) v j :=
      (measurable_pi_apply j).comp ((measurable_pi_apply v).comp
        ((measurable_pi_apply (Sum.inl (Sum.inr b) : CBlk r)).comp measurable_fst))
    exact (measurable_const.mul (hG _ v)).sub h2
  · refine measurable_pi_lambda _ fun v => ?_
    have h2 : Measurable fun z : (∀ q : CBlk r, CSpc ι k q) × (∀ q : CBlk r, CSpc ι k q) =>
        (z.1 (Sum.inr (Sum.inl p)) : ι → ℂ) v :=
      (measurable_pi_apply v).comp ((measurable_pi_apply (Sum.inr (Sum.inl p) : CBlk r)).comp measurable_fst)
    exact (hG _ v).sub h2
  · refine measurable_pi_lambda _ fun v => ?_
    have h2 : Measurable fun z : (∀ q : CBlk r, CSpc ι k q) × (∀ q : CBlk r, CSpc ι k q) =>
        (z.1 (Sum.inr (Sum.inr a)) : ι → ℝ) v :=
      (measurable_pi_apply v).comp ((measurable_pi_apply (Sum.inr (Sum.inr a) : CBlk r)).comp measurable_fst)
    exact (hH a v).sub h2
end Formalism.L2.SG.Pf.NcReal.JX
