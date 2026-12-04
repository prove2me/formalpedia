-- Prove2me | solution 1 for GlobalTheory.EndPullNu.norm_or_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:13:51.272164+00:00
-- url     : https://prove2.me/submissions/b31569f8-3a5d-43a4-b9d5-b2a7fbe12de2

import Mathlib
import Definitions.hex_51.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NuChain
import Definitions.hex_7b.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_NuChainPf
import Definitions.hex_db.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_NuExtDone
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OverExtOfPoints
import Definitions.hex_52.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_Imports
import Definitions.hex_18.hex_19.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PullbackValuationNormPel
import Definitions.hex_bf.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionOfIntegralSectionIsIntegral
import Definitions.hex_80.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntOfVgeZero
import Definitions.hex_d8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricTranslatesMultiplicationPullbackDescrip
import Definitions.hex_2a.hex_e5.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PremisesMetRankOne
import Definitions.hex_56.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HypSEisensteinCurve
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueLiftSpecOfIsLocalizationAway
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_a9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsPullByEndOfPullRel
import Theorems.hex_3c.hex_43.Thm_GlobalTheory_EndPullNu_act_natCast
import Theorems.hex_8c.hex_2b.Thm_GlobalTheory_EndPullNu_act_eq_one_of_gen
import Theorems.hex_6a.hex_41.Thm_GlobalTheory_EndPullNu_eSec_comm
import Theorems.hex_3f.hex_87.Thm_GlobalTheory_EndPullNu_natCast_dvd_of_dvd
import Theorems.hex_75.hex_02.Thm_GlobalTheory_EndPullNu_trivial_of_mulA
import Theorems.hex_a4.hex_ee.Thm_GlobalTheory_EndPullNu_exists_iso_kTriv
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_AffineThickening_IsCoboundary_mul
import Theorems.hex_d1.hex_73.Thm_GlobalTheory_AffineThickening_Lifts_mul
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_aa.hex_61.Thm_GlobalTheory_EndCalc_Rep_mul
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_31.hex_60.Thm_GlobalTheory_FormalPoint_IsPointOf_mul
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_87.hex_ea.Thm_GlobalTheory_GeneratorLaw_Rep_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_65.hex_5c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DiagonalPowerBalanced_PowTauBalanced_act
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_6e.hex_53.Thm_GlobalTheory_JetSer_IsFPt_mul
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_8c.hex_20.Thm_GlobalTheory_PolBaseChange_eSec_comm
import Theorems.hex_4a.hex_95.Thm_GlobalTheory_QBox_SV_mul
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_00.hex_33.Thm_GlobalTheory_ThetaBundleSym_HasFactor_mul
import Theorems.hex_e6.hex_9d.Thm_GlobalTheory_ThetaModelGroup_RegAt_mul
import Theorems.hex_55.hex_b5.Thm_GlobalTheory_ThetaPtDet_act_natCast
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a8.hex_37.Thm_GlobalTheory_TwistZero_Triv_mul
import Theorems.hex_e1.hex_a1.Thm_GlobalTheory_UT_CoefVal_HV_mul
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_UU_BoxSec_Rep_mul
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_25.hex_7f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_act_natCast
import Theorems.hex_b3.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_DVR_isDominant_jK
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_52.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ext_of_schDom
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_8d.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_H1_dimSplit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.PullbackSections IsLocalRing
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.EndPullNu
open GlobalTheory.CechPic
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
  {t : SAB H (Sp V)} {tK : SAB H (Sp (FractionRing V))} (m : SABMap tK t (Out.jK V))
namespace GlobalTheory.EndPullNu
theorem _root_.solution [CharZero V] (w : LB.Iso tK.PP.L (t.PP.L.pull m.φ)) (hw : w.IsGen)
    (P : PELUnif (maximalIdeal V) t) (π : 𝓞 E) (a b : ℕ) (ha : 0 < a)
    (α₀ : LB.Gen (LB.LinComb tK.PP.L (K := Fin 2) ![𝟙 tK.G.left, (tK.act.act π).left] ![(a : ℤ), -(b : ℤ)]))
    (hα : α₀.IsGen) :
    (∃ N : ℕ, 0 < N ∧ 0 < b ∧ π * H.bar π = N ∧ a = b * N) ∨
      (t.G.hom ≫ eSec t.G = 𝟙 _ ∧ Subsingleton P.D.toPre.X) := by
  obtain ⟨⟨e, he⟩, hK⟩ := exists_iso_kTriv m w hw P
  have h := act_eq_one_of_gen tK hK π a b α₀ hα
  by_cases hd : (a : 𝓞 E) - b * (π * H.bar π) = 0
  · left
    have hd' := sub_eq_zero.1 hd
    obtain ⟨N, rfl⟩ := natCast_dvd_of_dvd (E := E) ⟨_, hd'⟩
    have hb : 0 < b := Nat.pos_of_mul_pos_right ha
    refine ⟨N, Nat.pos_of_mul_pos_left ha, hb, ?_, rfl⟩
    rw [Nat.cast_mul] at hd'
    exact (mul_left_cancel₀ (Nat.cast_ne_zero.2 hb.ne') hd').symm
  right
  set d : 𝓞 E := (a : 𝓞 E) - b * (π * H.bar π)
  have hM : Ideal.absNorm (Ideal.span {d}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hd
  obtain ⟨d', hd'⟩ := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span {d}))
  have := tK.act.hom d'
  have h₁ : mulA tK.G (Ideal.absNorm (Ideal.span {d})) = 1 := by
    rw [← act_natCast, hd', tK.act.mul, h, MonObj.one_comp]
  have h₂ : mulA P.A.A (Ideal.absNorm (Ideal.span {d})) = 1 := by
    rw [← cancel_epi e.hom, MonObj.comp_one, mulA, MonObj.comp_pow, Category.comp_id, ← Category.id_comp e.hom,
      ← MonObj.pow_comp]
    exact (congrArg (· ≫ e.hom) h₁).trans (MonObj.one_comp _)
  have : CharZero (FractionRing V) := IsFractionRing.charZero_of_isFractionRing V
  obtain ⟨h₃, hg⟩ := trivial_of_mulA P.A (Nat.one_le_iff_ne_zero.2 hM) h₂
  have h₄ : 𝟙 tK.G = 1 := by
    rw [← cancel_mono e.hom, Category.id_comp, MonObj.one_comp, ← Category.comp_id e.hom, h₃, MonObj.comp_one]
  constructor
  · have := t.semi.smooth
    have := t.semi.separated
    have : IsDominant (Out.jK V) := isDominant_jK
    have := IsSchemeTheoreticallyDominant.of_isDominant (Out.jK V)
    have : IsSchemeTheoreticallyDominant m.φ := IsSchemeTheoreticallyDominant.of_isPullback m.cart.1.flip
    have e₀ : eSec t.G ≫ t.G.hom = 𝟙 _ := Over.w η[t.G]
    refine ext_of_schDom t.G.hom (by rw [Category.assoc, e₀, Category.id_comp]; exact Category.comp_id _) m.φ ?_
    have e₁ : tK.G.hom ≫ eSec tK.G = 𝟙 tK.G.left := by
      have := congrArg (fun q => q.left) h₄
      rw [Hom.one_def] at this
      exact this.symm
    have e₂ : Out.jK V ≫ eSec t.G = eSec tK.G ≫ m.φ := (eSec_comm m).symm
    rw [Category.comp_id, ← Category.assoc, m.cart.1.w, Category.assoc]
    exact (congrArg (tK.G.hom ≫ ·) e₂).trans (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ m.φ) e₁)).trans
      (Category.id_comp _))
  · have := H1.dimSplit E H V t P
    exact (Module.finrank_eq_zero_iff_of_free ℤ _).1 (by omega)
end GlobalTheory.EndPullNu
