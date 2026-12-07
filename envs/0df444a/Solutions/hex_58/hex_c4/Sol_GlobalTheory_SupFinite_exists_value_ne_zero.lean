-- Prove2me | solution 1 for GlobalTheory.SupFinite.exists_value_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:58:34.663701+00:00
-- url     : https://prove2.me/submissions/0117617c-cbc6-4d67-a3cc-7cd829fa798c

import Mathlib
import Definitions.hex_37.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGood
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_0c.hex_6d.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtGeo
import Definitions.hex_8e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsModelPushInvertibleOverCompleteDVR
import Definitions.hex_81.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIntegralFramesModelInvertiblePushforward
import Definitions.hex_86.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NumberFieldFinitePlaceCompletionEmbedding
import Definitions.hex_01.hex_96.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NaturalRuleValueBaseChangeOfIsReduced
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_c9.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NoCommonZeroOfFiniteValues
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_9b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompactifiedModuliPartOne
import Definitions.hex_f5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevel
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_c8.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FullObjOfSecondTyping
import Definitions.hex_62.hex_3f.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_CubeMapTripleProductUnique
import Definitions.hex_62.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTopBaseModel
import Definitions.hex_88.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoOfNoTwoTorsion
import Definitions.hex_e5.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupSetFinitelyGenerated
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_97.hex_ac.Thm_GlobalTheory_FrameCmp_GeoCmp_field
import Theorems.hex_05.hex_95.Thm_GlobalTheory_FrameCmp_TraitCmp_field
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_37.hex_7a.Thm_GlobalTheory_Reg_evLaws_genFr_atlas
import Theorems.hex_60.hex_6e.Thm_GlobalTheory_Reg_evR_baseChange_of_isReduced
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.GoodPts
open GlobalTheory GlobalTheory.SupFinite
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  (Xo : Moduli Dw l) (c : Coeff l)
namespace GlobalTheory.SupFinite
theorem _root_.solution {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} {f : Rul Xo c} (hf : f ∈ sec Xo c a n) (h0 : f ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra c.F L) (y : FrPt Xo c L), evR Xo c f y ≠ 0 := by
  have hL := (GlobalTheory.Reg.evLaws_genFr_atlas E H Dw l Xo c).1
  obtain ⟨q, hq⟩ := Function.ne_iff.1 h0
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hq
  have : IsReduced q.R := (Ideal.isRadical_iff_quotient_reduced q.I).1 q.rad
  have hev : evR Xo c f y = f q y := by
    have hT := hL.test q.R y
    unfold evR evalAt
    rw [dif_pos hT]
    exact (hf.1 _ _ _ _ _ hT.choose_spec.choose_spec.choose_spec).symm
  have hM : ∃ M : Ideal q.R, M.IsMaximal ∧ f q y ∉ M := by
    by_contra hcon
    push Not at hcon
    have h1 : f q y ∈ (⊥ : Ideal q.R).jacobson := Ideal.mem_sInf.2 fun M hM => hcon M hM.2
    rw [IsJacobsonRing.out inferInstance (Ideal.isRadical_bot (R := q.R))] at h1
    exact hy h1
  obtain ⟨M, hMmax, hM⟩ := hM
  let _ : Field (q.R ⧸ M) := Ideal.Quotient.field M
  have : Module.Finite c.F (q.R ⧸ M) := finite_of_finite_type_of_isJacobsonRing c.F (q.R ⧸ M)
  have : NumberField (q.R ⧸ M) := NumberField.of_module_finite c.F (q.R ⧸ M)
  obtain ⟨z, hz⟩ := hL.bc q.R (q.R ⧸ M) (Ideal.Quotient.mkₐ c.F M) y
  refine ⟨q.R ⧸ M, inferInstance, inferInstance, inferInstance, z, ?_⟩
  rw [GlobalTheory.Reg.evR_baseChange_of_isReduced E H Dw l Xo c hL a n f hf _ _ _ y z hz, hev]
  exact fun h => hM (Ideal.Quotient.eq_zero_iff_mem.1 h)
end GlobalTheory.SupFinite
