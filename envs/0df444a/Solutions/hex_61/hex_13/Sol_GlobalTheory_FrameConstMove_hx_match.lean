-- Prove2me | solution 1 for GlobalTheory.FrameConstMove.hx_match
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T00:02:43.265617+00:00
-- url     : https://prove2.me/submissions/4784cc65-25d2-4a5c-86f8-703599f78d00

import Mathlib
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_fd.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightTranslationLiftEqLevelMoveUnitConst
import Definitions.hex_35.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActLevMemCuspA
import Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisOApplyZero
import Definitions.hex_3d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermCColMulVec
import Definitions.hex_85.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualCHLat
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepLatticeStabilizerVacuumEqDetCharSmulStatement
import Definitions.hex_26.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DictionaryComponentFrameMarkingUniformisation
import Definitions.hex_92.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPairCharactersAtLevel
import Definitions.hex_0f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelFormCompatBaseEmbedding
import Definitions.hex_32.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevAgreesOfIsLift
import Definitions.hex_92.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramNegTransposeDiag
import Definitions.hex_05.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstRelIffTwistFactorAt
import Definitions.hex_9c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelAtEachIndex
import Definitions.hex_a1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrMoveValues
import Definitions.hex_6e.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLetterRowWeightDictionary
import Definitions.hex_1e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnalyticFibreUnitFrameUniformisation
import Definitions.hex_8e.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnFibLift
import Definitions.hex_35.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CastFrMemDom
import Definitions.hex_94.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesSecond
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_bd.hex_24.Thm_GlobalTheory_CM_HermSq_IsSumOfNorms_zero
import Theorems.hex_8d.hex_e2.Thm_GlobalTheory_Dict_SameSp_EF_eq
import Theorems.hex_cb.hex_d0.Thm_GlobalTheory_Dict_SameSp_castFr_mem_dom
import Theorems.hex_b2.hex_0d.Thm_GlobalTheory_Dict_hx_eq_hermForm
import Theorems.hex_dc.hex_7e.Thm_GlobalTheory_Dict_hx_laws
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_RigidGeneric_Agr_zero
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_57.Thm_GlobalTheory_SymLin_Rep_zero
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_97.hex_e6.Thm_GlobalTheory_ThFr_Hm_isHermitian
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_9d.hex_b9.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_EF_eq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameConstMove
open NumberField Matrix Complex ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.LevelCusp
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ} {X X' : Data E r}
namespace GlobalTheory.FrameConstMove
theorem _root_.solution (h : SameSp X X') {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {idx : Fin g ≃ X.Ψ × Fin r}
    {bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X'.Λ} {idx' : Fin g ≃ X'.Ψ × Fin r} (hs : IsSympl X bas) (hs' : IsSympl X' bas')
    {x : Frame X.Ψ r} (hxd : x ∈ X.dom) (hpv : ∀ v, pv X idx x v = pv X' idx' (castFr h.psi x) v)
    {δ : GL (Fin r) E} (hδ : IsUn X' δ) (z w : Fin g → ℂ) :
    hx X' bas' idx' (lact δ (castFr h.psi x)) z w = hx X bas idx x z w := by
  obtain ⟨-, -, him, -⟩ := hx_laws E r X g bas idx 0 hs Even.zero x hxd
  obtain ⟨-, -, -, -, -, -, huniq, hinv⟩ := hx_laws E r X' g bas' idx' 0 hs' Even.zero _ (h.castFr_mem_dom hxd)
  rw [(hinv δ hδ).2.2.2, hx_eq_hermForm idx]
  refine ((huniq X'.Λ X'.Λ_span).2 _ (Hm_isHermitian idx hs hxd) (fun u _ v _ => ?_) z w).symm
  rw [← hpv, ← hpv, ← hx_eq_hermForm, him, h.EF_eq]
end GlobalTheory.FrameConstMove
