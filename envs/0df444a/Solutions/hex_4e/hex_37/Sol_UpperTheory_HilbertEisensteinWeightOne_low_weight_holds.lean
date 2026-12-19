-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.low_weight_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T19:52:16.752063+00:00
-- url     : https://prove2.me/submissions/2632bf14-6845-46c7-b80e-ff8fa2373876

import Definitions.hex_0c.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SSmooth
import Definitions.hex_44.hex_16.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_CentralCharacterHolds
import Definitions.hex_49.hex_9f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_LibFresh
import Definitions.hex_37.hex_ed.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ChartEisIntDifferentiableAt
import Definitions.hex_b6.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_EisensteinLowWeight
import Theorems.hex_3b.hex_ce.Thm_UpperTheory_HilbertEisensteinWeightOne_eisensteinLowWeight_lieD_XZ_eq_zero
import Theorems.hex_75.hex_5d.Thm_UpperTheory_HilbertEisensteinWeightOne_eisensteinLowWeight_pointwise
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_5c.hex_2f.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_lie
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_00.hex_bf.Thm_Formalism_HermitianLattices_GL2PrimeSums_TailSumsHookFormulaTorsion_pointwise
import Theorems.hex_1a.hex_76.Thm_Formalism_InvariantFactorPaths_G7_TwoS_integral_sub
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_33.hex_35.Thm_GlobalTheory_ConstTan_IsJet_const_mul
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_15.hex_56.Thm_GlobalTheory_IsPshC2On_const_mul
import Theorems.hex_98.hex_5e.Thm_GlobalTheory_LastSteps_Good_const_mul
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_ce.hex_dc.Thm_GlobalTheory_ProdThetaConj_ConjPair_const_mul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_8b.hex_46.Thm_GlobalTheory_ThetaAlgebraic_Good_const_mul
import Theorems.hex_88.hex_4b.Thm_PI_LocMassTypW_SD_ext
import Theorems.hex_f4.hex_9d.Thm_PI_SzCt_UnitaryGroupMassFormula_rowA
import Theorems.hex_94.hex_d6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_ext
import Theorems.hex_33.hex_4f.Thm_PI_VolStabSW_HasDens_const_mul
import Theorems.hex_f1.hex_54.Thm_PI_VolStabS_HasDens_const_mul
import Theorems.hex_f1.hex_90.Thm_PI_VolStabW_HasDens_const_mul
import Theorems.hex_89.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_eB
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_39.hex_5c.Thm_UpperTheory_HilbertEisensteinWeightOne_lieD_Eis_eq_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open scoped Matrix
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open UpperTheory.HilbertEisensteinWeightOne.eisensteinLowWeight
namespace UpperTheory.HilbertEisensteinWeightOne
theorem _root_.solution : SPois → SInt → SSmooth → SLow := by
  intro hP hI hS F _ _ _ ω c H hs v
  set φ : UpperTheory.V.TR.Sm F 2 := ⟨Eis ω (Phi c), hs⟩
  have hA : UpperTheory.V.TR.Eop v 0 0 φ - UpperTheory.V.TR.Eop v 1 1 φ = UpperTheory.V.TR.lie F 2 (XA v) φ := by
    unfold UpperTheory.V.TR.Eop
    rw [← LinearMap.sub_apply, ← map_sub]
    rfl
  have hB : UpperTheory.V.TR.Eop v 0 1 φ + UpperTheory.V.TR.Eop v 1 0 φ = UpperTheory.V.TR.lie F 2 (XB v) φ := by
    unfold UpperTheory.V.TR.Eop
    rw [← LinearMap.add_apply, ← map_add]
    rfl
  rw [hA, hB]
  apply Subtype.ext
  funext g
  show UpperTheory.V.TR.lieD (XA v) (Eis ω (Phi c)) g = Complex.I * UpperTheory.V.TR.lieD (XB v) (Eis ω (Phi c)) g
  obtain ⟨iA, eA⟩ := UpperTheory.HilbertEisensteinWeightOne.lieD_Eis_eq_integral hP hI H g (XA v)
  obtain ⟨iB, eB⟩ := UpperTheory.HilbertEisensteinWeightOne.lieD_Eis_eq_integral hP hI H g (XB v)
  obtain ⟨-, eZ⟩ := UpperTheory.HilbertEisensteinWeightOne.lieD_Eis_eq_integral hP hI H (g * UpperTheory.V.TR.infGL F 2 (eps v)) (XZ v)
  have hZ0 := lieD_XZ_eq_zero hP hI hS H hs v (g * UpperTheory.V.TR.infGL F 2 (eps v))
  have hsum : ∀ h : GA F 2, Summable (fun ξ : {ξ : Fin 2 → F // ξ ≠ 0} =>
      Phi c (rowA ξ.1 ᵥ* (h : Matrix (Fin 2) (Fin 2) (Ad F)))) := fun h =>
    ((hP F ω c H).choose_spec h).1.of_norm
  have hint := integral_sub iA (iB.const_mul Complex.I)
  rw [integral_const_mul] at hint
  have hpt : (fun p : {r : ℝ // 0 < r} × normOneSubgroup F =>
      UpperTheory.V.TR.lieD (XA v) (fun g' => eisInt ω (Phi c) g' p.1 p.2) g -
        Complex.I * UpperTheory.V.TR.lieD (XB v) (fun g' => eisInt ω (Phi c) g' p.1 p.2) g) =
      fun p => UpperTheory.V.TR.lieD (XZ v) (fun g' => eisInt ω (Phi c) g' p.1 p.2) (g * UpperTheory.V.TR.infGL F 2 (eps v)) :=
    funext fun p => pointwise c ω v g p.1 p.2 hsum
  rw [hpt, ← eZ, hZ0, ← eA, ← eB] at hint
  linear_combination -hint
end UpperTheory.HilbertEisensteinWeightOne
