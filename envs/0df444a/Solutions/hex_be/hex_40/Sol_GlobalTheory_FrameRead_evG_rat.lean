-- Prove2me | solution 1 for GlobalTheory.FrameRead.evG_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:45:04.637301+00:00
-- url     : https://prove2.me/submissions/a4abfbbe-3cce-4407-95f5-e15922877ad5

import Mathlib
import Definitions.hex_6c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinIndOfBasis
import Definitions.hex_67.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualWeylTensorLiftCoefficientSpaceStatement
import Definitions.hex_ff.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylTensorLiftEquivariantStatement
import Definitions.hex_7f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPhiOfFrameInjectiveShiftStatement
import Definitions.hex_4a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalisedStandardWeylOfLiftMemStatement
import Definitions.hex_6b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnimodularMatricesPreserveFrameLatticesStatement
import Definitions.hex_b2.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalBasisIntegralRelativeAdelicPointStatement
import Definitions.hex_7a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicPointIntegralRelativeLocalBasisStatement
import Definitions.hex_33.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalBasisDualBasisEmbeddedLatticeStatement
import Definitions.hex_a4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntermediateFieldPadicIntegersEqNormLeOneStatement
import Definitions.hex_d3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeOneIffIntegralAtPadicEmbeddingPlaceStatement
import Definitions.hex_a1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqOneOfIsLocEnv
import Definitions.hex_ca.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SplitOffBadOfSuppSplitOff
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TransportedLatticeLocalizationFreeLeCoefficientS
import Definitions.hex_67.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadsAtSmallPlace
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dd.hex_f8.Thm_GlobalTheory_SplitChart_comp_apply
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_7a.hex_f9.Thm_GlobalTheory_SqZero_IsAway_mem_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpFrame GlobalTheory.ExpTie GlobalTheory.FrameOf
open Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LD Formalism.GradedWeylDivisibility MvPolynomial
open GlobalTheory GlobalTheory.FrameRead
open Formalism.IndefR.Bridge
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V : Formalism.BasicNotions.TH.HSp D) {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.FrameRead
theorem _root_.solution {ev : D.what₂.Tau → (FiniteAdeleRing (𝓞 D.host.F) D.host.F ⊗[D.host.F] D.host.E →+* PadicAlgCl l)}
    {inc : D.what₂.Tau → (D.host.E →+* PadicAlgCl l)} (hev : ∀ τ x, ev τ (1 ⊗ₜ[D.host.F] x) = inc τ x) (γ : Formalism.L2.Theta.GQ V) :
    ∃ γE, IsRatMat V γ γE ∧ evG V ev (ratF V γ) = fun τ => Matrix.GeneralLinearGroup.map (inc τ) γE := by
  obtain ⟨γE, hγ⟩ : ∃ γE, IsRatMat V γ γE := by
    obtain ⟨x, hx⟩ := γ
    obtain ⟨y, -, hy⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 hx)
    exact ⟨y, hy.symm⟩
  refine ⟨γE, hγ, funext fun τ => Units.ext (Matrix.ext fun a b => ?_)⟩
  have e : Units.val (Formalism.L2.Theta.finHom V (γ : Formalism.L2.Theta.GA D V)) a b = (1 : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F) ⊗ₜ[D.host.F] γE.val a b := by
    have hγ' : Formalism.L2.Theta.matHom V (γ : Formalism.L2.Theta.GA D V) = _ := hγ
    rw [Formalism.L2.Theta.finHom, MonoidHom.comp_apply, hγ']
    show (Algebra.TensorProduct.map (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sndA D.host.F) (AlgHom.id D.host.F D.host.E))
      ((1 : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF D.host.F) ⊗ₜ[D.host.F] (γE.val a b)) = _
    rw [Algebra.TensorProduct.map_tmul, map_one]
    rfl
  show ev τ (Units.val (Formalism.L2.Theta.finHom V (γ : Formalism.L2.Theta.GA D V)) a b) = inc τ (γE.val a b)
  rw [e]
  exact hev τ _
end GlobalTheory.FrameRead
