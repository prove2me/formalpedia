-- Prove2me | solution 1 for GlobalTheory.DetHT.AnyLev.isHTChange_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T06:55:43.45129+00:00
-- url     : https://prove2.me/submissions/803d6974-64a3-4a8b-931b-fd34ce8cfe56

import Mathlib
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_8a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateConstantEverywhere
import Definitions.hex_66.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanExistenceEverywhere
import Definitions.hex_4f.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLawsOfSignature
import Definitions.hex_3d.hex_82.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FnAlgClosedOfFixedPoints
import Definitions.hex_61.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntFrBelow
import Definitions.hex_7d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestValueEqConstMulReadingSecZ
import Definitions.hex_be.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliSchemeLevelMapsHeckePoints
import Definitions.hex_f5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevel
import Definitions.hex_0d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LevelOfSplitAndLevelCoeffExist
import Definitions.hex_19.hex_db.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FieldTwistConditions
import Definitions.hex_6e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoveringHypAnyLevel
import Theorems.hex_cf.hex_85.Thm_GlobalTheory_DetHT_AnyLev_htLat_eq
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_4a.hex_24.Thm_Formalism_L2_Pj_LieRel_comb_iff
import Theorems.hex_e8.hex_9f.Thm_Formalism_L2_Pj_LocFldPf_isAdicComplete
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_b5.hex_f0.Thm_GlobalTheory_CompHt_IsHTChange_exists_frBor
import Theorems.hex_19.hex_8f.Thm_GlobalTheory_Conormal_map_id
import Theorems.hex_cd.hex_6f.Thm_GlobalTheory_CovPull_frBor_down
import Theorems.hex_bc.hex_fd.Thm_GlobalTheory_DetLine_EigParts_comb_iff
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_7e.hex_be.Thm_GlobalTheory_FlagEmb_IsLieEmb_comb_iff
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_54.hex_9f.Thm_GlobalTheory_FrameLift_comb_iff
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_95.hex_d0.Thm_GlobalTheory_GradedPieces_comb_iff
import Theorems.hex_2a.hex_ed.Thm_GlobalTheory_HTMap_FP_Full_at
import Theorems.hex_40.hex_c8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ConjugatePlaceEigen_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_0b.hex_99.Thm_GlobalTheory_IntegralPull_comb_iff
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_1a.hex_ee.Thm_GlobalTheory_LieLocBasis_comb_iff
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_3f.hex_e7.Thm_GlobalTheory_PointOfFrames_exists_frBor
import Theorems.hex_91.hex_6b.Thm_GlobalTheory_PowBasis_comb_iff
import Theorems.hex_0d.hex_b9.Thm_GlobalTheory_Proof_frame_combination_coeff_unique_comb_iff
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_9f.hex_2e.Thm_GlobalTheory_Reg_ChartInhab_comb_iff
import Theorems.hex_60.hex_1e.Thm_GlobalTheory_Reg_ReframeEx_comb_iff
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_50.hex_dd.Thm_GlobalTheory_ShFam_Descent_TanRel_comb_iff
import Theorems.hex_0d.hex_15.Thm_GlobalTheory_ShFam_Descent_exists_frBor
import Theorems.hex_6e.hex_ed.Thm_GlobalTheory_ShFam_OpenReg_comb_iff
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_45.hex_70.Thm_GlobalTheory_ShFam_Pad_Pull_comb_iff
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_83.hex_69.Thm_GlobalTheory_ThetaGeom_comb_iff
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_c9.hex_e9.Thm_GlobalTheory_TransferCompare_comb_iff
import Theorems.hex_e3.hex_44.Thm_GlobalTheory_TwistBC_Tr_comb_iff
import Theorems.hex_c4.hex_c6.Thm_GlobalTheory_TwistBC_comb_iff
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bf.hex_a8.Thm_P2M_Formalism_BasicNotions_Examples__GatR_isAdicComplete_e5d83f2ed8a2
import Theorems.hex_0a.hex_b8.Thm_P2M_GlobalTheory_SW_Nbr_Int__symm_b5c59deb8a7e
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open scoped NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory GlobalTheory.DetHT GlobalTheory.DetHT.AnyLev
open GlobalTheory.CovPull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ} (d : DeltaDat Xo c n)
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O] [Algebra O C]
  [StarRing (𝓞 E)]
variable [Algebra c.F C] [Algebra d.c₂.F C] [IsAlgClosed C] [CharZero C] [Algebra ℤ_[p] C] [Algebra ℤ_[p] O]
  [IsScalarTower ℤ_[p] O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
namespace GlobalTheory.DetHT.AnyLev
theorem _root_.solution (hc : ∀ a : c.F, algebraMap d.c₂.F C (d.eF a) = algebraMap c.F C a) {P : Point p v O (𝓞 E)}
    {ψ : P.A.A.left ⟶ d.Xo₂.univ.t.G.left} {z₂ y₂ : FrPt d.Xo₂ d.c₂ C} {z y : FrPt Xo c C} (hz : FrOver d z₂ z)
    (hy : FrOver d y₂ y) (h : IsHTChange P ψ z₂ y₂) : IsHTChange P (ψ ≫ d.m.φ) z y := by
  obtain ⟨t, hb, ht⟩ := h.exists_frBor
  obtain ⟨ex, -, pm, q₁, q₂, q₃⟩ := frBor_down d hz hy hb
  obtain ⟨g, a, x, ⟨h1, h2, -⟩, hg, -, hL, hB⟩ := h
  refine ⟨g, t none, x, ⟨ex, fun τ i => ?_, pm, q₁, ?_, q₃⟩, hg, ht, fun τ j => ?_, fun τ => ?_⟩
  · have := (GlobalTheory.FrameLift.comb_iff d.m hz.1 (fun j => (z₂.tan τ j).1) (g τ i) (h1 ▸ (y₂.tan τ i).1)).1 (h2 τ i)
    rw [funext (hz.2.1 τ), hy.2.1] at this
    exact this
  · rw [q₂, show spMap (RingHom.id C) = 𝟙 _ from Spec.map_id _]
    exact (Category.comp_id _).symm
  · obtain ⟨xG, u', k₁, k₂, k₃⟩ := hL τ j
    exact ⟨xG, u', k₁, by rw [← Category.assoc, k₂, hz.2.1], k₃⟩
  · rw [← htLat_eq d hc]
    exact hB τ
end GlobalTheory.DetHT.AnyLev
