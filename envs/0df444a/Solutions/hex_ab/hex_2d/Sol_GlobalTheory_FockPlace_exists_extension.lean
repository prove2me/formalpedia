-- Prove2me | solution 1 for GlobalTheory.FockPlace.exists_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:43:43.916281+00:00
-- url     : https://prove2.me/submissions/80da7215-dad0-4a39-9098-a9239cf33679

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_58.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceAtIff
import Definitions.hex_e6.hex_33.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExOneEqSelf
import Definitions.hex_d4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationCommFockPolynomialVectors
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_57.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRealPlaceSymplecticFormPositiveComplexStru
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPureTensorO
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FockVectorsChainIsVacuumOffThetaLevels
import Definitions.hex_b1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsPassPlaceModelsLargeDepth
import Theorems.hex_a2.hex_24.Thm_GlobalTheory_FockPlace_finPart_eInf_smul
import Theorems.hex_1f.hex_18.Thm_GlobalTheory_FockPlace_infPart_eInf_smul
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_35.hex_a6.Thm_GlobalTheory_AbLaw_CechOne_exists_extend
import Theorems.hex_cb.hex_cf.Thm_GlobalTheory_AdelicU_IsRestrProd_smul_fin
import Theorems.hex_c4.hex_82.Thm_GlobalTheory_FamIntAt_exists_extend
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_FinTranslate_heisO_heisO
import Theorems.hex_d9.hex_b6.Thm_GlobalTheory_FinTranslate_isThetaFunO_heisO
import Theorems.hex_ca.hex_0e.Thm_GlobalTheory_FinTranslate_smul_fin
import Theorems.hex_28.hex_ab.Thm_GlobalTheory_FinTranslate_symplOH_add_left
import Theorems.hex_66.hex_00.Thm_GlobalTheory_FinTranslate_symplOH_real_fin
import Theorems.hex_7b.hex_c4.Thm_GlobalTheory_FinWeilO_exists_extend
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_61.hex_3c.Thm_GlobalTheory_HolHom_map_zero_eq_one
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_5f.hex_bd.Thm_GlobalTheory_Mem_WeilOriented_exists_extend
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_00.hex_b3.Thm_GlobalTheory_OrientedHeis_heisO_heisO
import Theorems.hex_c5.hex_35.Thm_GlobalTheory_OrientedHeis_symplOH_add_left
import Theorems.hex_6c.hex_77.Thm_GlobalTheory_OrientedHeis_theta_add
import Theorems.hex_82.hex_47.Thm_GlobalTheory_OrientedHeis_theta_smul
import Theorems.hex_e1.hex_69.Thm_GlobalTheory_OrientedHeis_theta_zero
import Theorems.hex_c3.hex_1d.Thm_GlobalTheory_PeriodChart_exists_extend
import Theorems.hex_ca.hex_46.Thm_GlobalTheory_RealWeil_exists_extend
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_36.hex_c2.Thm_GlobalTheory_SplitScalar_heisO_heisO
import Theorems.hex_2e.hex_4b.Thm_GlobalTheory_SplitScalar_symplOH_add_left
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4d.hex_ff.Thm_GlobalTheory_ThetaClosed_finPart_eInf_smul
import Theorems.hex_7b.hex_f1.Thm_GlobalTheory_UniformLift_map_zero_eq_one
import Theorems.hex_18.hex_bf.Thm_GlobalTheory_WeilVacMove_heisO_heisO
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_09.hex_3f.Thm_P2M_Formalism_FourierDecayAlt_P_S3x8_map_smul__256ab68aac63
import Theorems.hex_ae.hex_09.Thm_P2M_Formalism_FourierDecayAlt_P_SignAntidiagonal_smul_mem__5661bbd89423
import Theorems.hex_68.hex_b2.Thm_P2M_ReciprocityTheory_ChartRestriction_G_FD_HermitianPairingAlgebra_smul_mem__5cba0dccb7e4
import Theorems.hex_5f.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_I2_TorusAtDataPf_proj
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_4c.hex_1b.Thm_Reformulated_AutPerF_Ainf_theta_smul
import Theorems.hex_4e.hex_96.Thm_Reformulated_AutPerF_BdRPlus_theta_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FockPlace
open GlobalTheory.FinTranslate GlobalTheory.FockCompare
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D}
namespace GlobalTheory.FockPlace
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (F₀ : (WO S T → ℂ) → (WO S T → ℂ))
    (hlin : ∀ (c : ℂ) f g, IsThetaFunO ψ S T f → IsThetaFunO ψ S T g → F₀ (c • f + g) = c • F₀ f + F₀ g)
    (hcomm : ∀ u : WO S T, u.map (infPart D) = 0 → ∀ f, IsThetaFunO ψ S T f →
      F₀ (heisO ψ S T u f) = heisO ψ S T u (F₀ f)) :
    ∃ F : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ), (∀ f, IsThetaFunO ψ S T f → F f = F₀ f) ∧
      ∀ u : WO S T, u.map (infPart D) = 0 → ∀ f, F (heisO ψ S T u f) = heisO ψ S T u (F f) := by
  let U : Submodule ℂ (WO S T → ℂ) :=
    { carrier := {g | IsThetaFunO ψ S T g}
      add_mem' := fun ha hb => GlobalTheory.OrientedHeis.theta_add ha hb
      zero_mem' := GlobalTheory.OrientedHeis.theta_zero
      smul_mem' := fun c _ hg => GlobalTheory.OrientedHeis.theta_smul c hg }
  have h0 : F₀ 0 = 0 := by
    have := hlin 1 0 0 GlobalTheory.OrientedHeis.theta_zero GlobalTheory.OrientedHeis.theta_zero
    rw [one_smul, one_smul, add_zero] at this
    exact left_eq_add.1 this
  let L₀ : U →ₗ[ℂ] (WO S T → ℂ) :=
    { toFun := fun g => F₀ g
      map_add' := fun a b => by
        have := hlin 1 a b a.2 b.2
        rwa [one_smul, one_smul] at this
      map_smul' := fun c a => by
        have := hlin c a 0 a.2 GlobalTheory.OrientedHeis.theta_zero
        rwa [add_zero, h0, add_zero] at this }
  obtain ⟨L, hL⟩ := L₀.exists_extend
  have hL' : ∀ g, IsThetaFunO ψ S T g → L g = F₀ g := fun g hg => LinearMap.congr_fun hL ⟨g, hg⟩
  have hr : ∀ w : WO S T, (eInf D • w).map (finPart D) = 0 := fun w =>
    Matrix.ext fun i j => finPart_eInf_smul (w i j)
  have hf : ∀ w : WO S T, (w - eInf D • w).map (infPart D) = 0 := fun w => Matrix.ext fun i j => by
    show infPart D (w i j - eInf D • w i j) = 0
    rw [RingHom.map_sub, infPart_eInf_smul, sub_self]
  let F : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ) :=
    LinearMap.pi fun w => (LinearMap.proj (eInf D • w) : (WO S T → ℂ) →ₗ[ℂ] ℂ) ∘ₗ L ∘ₗ heisL S T ψ (w - eInf D • w)
  have hF : ∀ g w, F g w = L (heisO ψ S T (w - eInf D • w) g) (eInf D • w) := fun _ _ => rfl
  refine ⟨F, fun f h => funext fun w => ?_, fun u hu f => funext fun w => ?_⟩
  · rw [hF, hL' _ (isThetaFunO_heisO hψ.1.1 hψ.1.2.1 h (hf w)), hcomm _ (hf w) f h, heisO,
      symplOH_real_fin (hf w) (hr w), ψ.map_zero_eq_one, one_mul, add_sub_cancel]
  · have e : symplOH S T w u = symplOH S T (w - eInf D • w) u := by
      conv_lhs => rw [← sub_add_cancel w (eInf D • w)]
      rw [symplOH_add_left, symplOH_real_fin hu (hr w), add_zero]
    rw [hF, heisO_heisO, map_smul, heisO, hF, smul_add, smul_fin hu, add_zero, e, add_sub_right_comm]
    rfl
end GlobalTheory.FockPlace
