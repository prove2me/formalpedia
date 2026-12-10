-- Prove2me | solution 1 for GlobalTheory.DblTargetTheta.mixT_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T10:48:43.864215+00:00
-- url     : https://prove2.me/submissions/707aff25-034d-4f2d-a272-0e55cbf19a91

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_cb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUgReindex
import Definitions.hex_80.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDblCoordDblD
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagInt
import Definitions.hex_07.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelWeilSectionDegeneratePrincipalSeriesLaw
import Definitions.hex_83.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedModelFormulasWittTarget
import Definitions.hex_36.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusOfNormEqAbs
import Definitions.hex_7b.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaFunctionThetaTransformRationalDarboux
import Definitions.hex_a0.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagonalSiegelParabolicRule
import Theorems.hex_cb.hex_4e.Thm_GlobalTheory_DblTargetTheta_ruleFac_eq
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_74.hex_06.Thm_GlobalTheory_Core_Rk_SWLaw_aP_decomp
import Theorems.hex_54.hex_59.Thm_GlobalTheory_Core_Rk_SWLaw_siegel_decomp
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_92.hex_8a.Thm_GlobalTheory_FinTranslate_symplOH_zero_left
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_7d.hex_c3.Thm_GlobalTheory_MixModel_symplOH_zero_left
import Theorems.hex_fd.hex_77.Thm_GlobalTheory_MixTargetProof_mixedTarget
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7f.hex_ed.Thm_GlobalTheory_ThetaSquare_symplOH_zero_left
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Datum GlobalTheory.Doubling
noncomputable section
open GlobalTheory GlobalTheory.DblTargetTheta
open MeasureTheory Formalism.IndefR.Datum GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.Core.Rk.SWLaw
variable {D : D7}
namespace GlobalTheory.DblTargetTheta
theorem _root_.solution (hP : GlobalTheory.Published.WeilRepresentationUnitaryPair) (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D)
    (χS : (AE D)ˣ →* Circle) (ωd : GA D S × GA D (dblSp T) →* Module.End ℂ (WO S (dblSp T) → ℂ))
    (hW : IsWeilDatumO ψ S (dblSp T) χS 1 ωd) (μ : Measure (Mx D T.rank S.rank)) (𝓕 : Set (Mx D T.rank S.rank))
    (hμ : IsCovolOne (ratMx D T.rank S.rank) μ 𝓕) (f : WO S (dblSp T) → ℂ) (hf : IsThetaFunO ψ S (dblSp T) f)
    (h : GA D (dblSp T)) (hs : h ∈ siegel T) (t : GL (Fin T.rank) (AF D.host.F ⊗[D.host.F] D.host.E))
    (ht : aP T ⟨h, hs⟩ = Matrix.GeneralLinearGroup.det t) :
    (dblDec T).mixT S ψ μ 𝓕 (ωd (1, h) f) 0 0 =
      GlobalTheory.DiagSiegel.ruleFac (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.cA D.sp.cm.sig) (GlobalTheory.WeilM.adeleClass D.host.F) χS
        (Fintype.card (Fin S.rank)) t * (dblDec T).mixT S ψ μ 𝓕 f 0 0 := by
  obtain ⟨om₀, h₀⟩ : ∃ om₀ : GA D S × GA D (zeroSp D) →* Module.End ℂ (WO S (zeroSp D) → ℂ),
      IsWeilDatumO ψ S (zeroSp D) χS 1 om₀ := by
    refine hP D ψ S (zeroSp D) χS 1 hW.std hW.hecS hW.hecT hW.resS ?_
    exact ⟨hW.resS.1, fun η _ a => by rw [show (zeroSp D).rank = 0 from rfl, pow_zero]; rfl⟩
  obtain ⟨a, c, hp⟩ := siegel_decomp T ⟨h, hs⟩
  have haP := aP_decomp T ⟨h, hs⟩ a c hp
  replace hp : h = (dblDec T).levi a * (dblDec T).nC c := hp
  have hF' := hW.om_pres (1, (dblDec T).nC c) f hf
  have hM := GlobalTheory.MixTargetProof.mixedTarget D ψ S (dblSp T) (zeroSp D) T.rank (dblDec T) χS 1 ωd om₀ hW h₀ μ 𝓕 hμ
  have h1 := (hM _ hF').levi a 0
  have h2 := (hM f hf).centre c 0
  have e1 : ωd (1, h) f = ωd (1, (dblDec T).levi a) (ωd (1, (dblDec T).nC c) f) := by
    rw [hp, ← Module.End.mul_apply, ← map_mul, Prod.mk_mul_mk, one_mul]
  have hq : (dblDec T).qT S c 0 = 0 := by rw [HypDec.qT, map_zero, symplOH_zero_left]
  rw [e1, h1, Matrix.zero_mul, h2, hq, AddChar.map_zero_eq_one, one_smul, Pi.smul_apply, smul_eq_mul,
    ruleFac_eq χS S.rank a t (haP.symm.trans ht)]
end GlobalTheory.DblTargetTheta
