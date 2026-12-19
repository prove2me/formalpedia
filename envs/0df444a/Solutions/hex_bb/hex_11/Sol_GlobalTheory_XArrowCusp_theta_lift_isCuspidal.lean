-- Prove2me | solution 1 for GlobalTheory.XArrowCusp.theta_lift_isCuspidal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T04:15:02.321752+00:00
-- url     : https://prove2.me/submissions/019fb9d3-19f8-48e1-8be7-a99898b4d650

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_29.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegativeThetaLevelThird
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_9c.hex_7a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_CuspTypeApproximationByFockLift
import Definitions.hex_f9.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegativeThetaLevelThirdStatement
import Definitions.hex_48.hex_27.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_TwistedThetaLiftIsCuspidal
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_08.hex_21.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_neg
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b8.hex_ce.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_neg
import Theorems.hex_26.hex_47.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_neg
import Theorems.hex_67.hex_15.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Bdd_neg
import Theorems.hex_92.hex_f5.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_neg
import Theorems.hex_25.hex_62.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_neg
import Theorems.hex_a9.hex_c2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_neg
import Theorems.hex_a2.hex_b2.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_neg
import Theorems.hex_8f.hex_e0.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_neg
import Theorems.hex_62.hex_78.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_neg
import Theorems.hex_6d.hex_66.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_neg
import Theorems.hex_74.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_neg
import Theorems.hex_8e.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_neg
import Theorems.hex_ad.hex_82.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_neg
import Theorems.hex_96.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_neg
import Theorems.hex_99.hex_7a.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_neg
import Theorems.hex_78.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_neg
import Theorems.hex_bc.hex_ca.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_neg
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_d2.hex_d7.Thm_Formalism_MainNotions_BridgeCSB_Fil_neg
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_7a.hex_2f.Thm_GlobalTheory_CuspLocApprox_isCuspFun_of_locApprox
import Theorems.hex_b0.hex_c5.Thm_GlobalTheory_FinWeilO_IsLatRep_cont
import Theorems.hex_cd.hex_93.Thm_GlobalTheory_FockAnalytic_OneStep_neg
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_df.hex_c2.Thm_GlobalTheory_IwahoriInj_Deep_neg
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_01.hex_b1.Thm_GlobalTheory_LowVanishObj_multT_apply_cusp
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_76.hex_e7.Thm_GlobalTheory_T_cusp_type_approximation_by_fock_lift
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_73.hex_39.Thm_PositivityTheory_RgUd_Form_U_Shell_IsTr_neg
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.XArrowCusp
namespace GlobalTheory.XArrowCusp
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.LiftsCuspidal → _root_.GlobalTheory.FunPr.ThetaLocalInputs → ∀ (D : D7), GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.Sizes D → ∀ (G₀ : Type) [Group G₀] [Fintype G₀] (Pl0 T : Type) (A : FamIn D.what₂.LL G₀ Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (G : GlobalTheory.Grid.GridPre R), GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.RowBase R → G.Is → ∀ t i j, i < D.R.m → j ≤ D.R.m → ∀ Φ, IsThetaFunO R.ψ (GlobalTheory.Grid.neg (G.V (i + 1) j).V) (G.V i j).V Φ → ∀ φ, GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.IsCuspOfType R.θ (G.V i j) φ → (∀ h, IntegrableOn (fun g => thetaKO (G.X i j).ω h g Φ * φ g) (G.meas t i j).fd (G.meas t i j).ν) → IsCuspFun (G.V (i + 1) j).V (fun h => ∫ g in (G.meas t i j).fd, thetaKO (G.X i j).ω h g Φ * φ g ∂(G.meas t i j).ν) := by
  intro hLC hP D hS G₀ _ _ Pl0 T A Ks _ _ _ R G hRB hG t i j hi hj Φ hΦ φ hφ hint
  refine GlobalTheory.CuspLocApprox.isCuspFun_of_locApprox fun C hC ε hε => ?_
  obtain ⟨n, f, p, F, v, hf, hF, happ⟩ :=
    _root_.GlobalTheory.T.cusp_type_approximation_by_fock_lift hLC hP D hS G₀ Pl0 T A Ks R G hRB hG t i j hi hj Φ hΦ φ hφ hint C hC ε hε
  have hX := (hLC D hS G₀ Pl0 T A Ks R G hRB hG).X t i j hi hj
  choose F' hF' hE using fun l => hX (f l) (hf l) (F l) (hF l)
  refine ⟨n, fun l => F' l ((G.X i j).It (p l) (v l)), fun l => ?_, fun x hx => ?_⟩
  · obtain ⟨h1, h2⟩ := GlobalTheory.LowVanishObj.multT_apply_cusp R.θ _ _ _ (F' l) (hF' l) ((G.X i j).It (p l) (v l))
    exact ⟨h1.toIsAutFun.cont, h1.toIsAutFun.left, h2⟩
  · have e : ∑ l, ∫ g in (G.meas t i j).fd, thetaKO (G.X i j).ω x g
          (GlobalTheory.Grid.fock R.ψ R.θ true (G.V (i + 1) j) (G.V i j) (f l) (p l)) * F l (v l) g ∂(G.meas t i j).ν =
        ∑ l, F' l ((G.X i j).It (p l) (v l)) x :=
      Finset.sum_congr rfl fun l _ => (hE l (p l) (v l) x).2
    rw [← e]
    exact happ x hx
end GlobalTheory.XArrowCusp
