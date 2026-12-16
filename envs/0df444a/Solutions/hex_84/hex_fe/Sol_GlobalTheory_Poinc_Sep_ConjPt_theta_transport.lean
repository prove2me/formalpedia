-- Prove2me | solution 1 for GlobalTheory.Poinc.Sep.ConjPt.theta_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:24:07.786172+00:00
-- url     : https://prove2.me/submissions/4360577f-07f1-4e40-bc64-506be097910a

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Definitions.hex_a8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePoints
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_5a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreIsoCarriesSharpPointsToConjugates
import Theorems.hex_34.hex_05.Thm_GlobalTheory_Poinc_Sep_ConjPt_exists_powSec
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_5a.hex_ee.Thm_GlobalTheory_CoverGlue_hom_ext
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_e4.hex_9f.Thm_GlobalTheory_HolGen_val_pull
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_56.hex_53.Thm_GlobalTheory_KernelYoneda_hom_ext
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6d.hex_a3.Thm_GlobalTheory_MatchCoord_MeetsOpens_hom_ext
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_07.hex_d9.Thm_GlobalTheory_QuotientDescent_hom_ext
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_SS_ArcInf_IsChart_hom_ext
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_fd.hex_0a.Thm_GlobalTheory_Specialise_LocAt_hom_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_5f.hex_b5.Thm_GlobalTheory_WeilExp_val_pull
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_39.hex_d0.Thm_GlobalTheory_ZM_SFam_hom_ext
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
open GlobalTheory.UT
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.ConjPt
open GlobalTheory.UT.SymFrame
open GlobalTheory.VVRank
variable {V : Type} [CommRing V] [IsDomain V] {D : DegPre V} {K : Type} [Field K] {B : Over (Sp K)} [GrpObj B]
namespace GlobalTheory.Poinc.Sep.ConjPt
theorem _root_.solution {θ : Th D.P} (hθ : GenAll D.P θ) {s' : Sp K ⟶ Sp V} {p p' : B.left ⟶ D.P.A.left}
    (hp' : IsPullback p' B.hom D.P.A.hom s') (ω : LB.Gen (LB.LinComb D.P.L ![p', p] ![1, -1])) (hω : ω.IsGen) :
    ∃ c : Γ(Sp K, ⊤), ∀ (y : 𝟙_ (Over (Sp K)) ⟶ B) (z : (𝟙_ (Over (Sp K))).left) (J), Good D.P.L z J →
      sval θ (y.left ≫ p) z J * (val ω y.left z J).val =
        gs (𝟙_ (Over (Sp K))).hom z ⊤ c * sval θ (y.left ≫ p') z J := by
  have hL := D.P.isLB
  let i : (Over.mk s' ⊗ D.P.A).left ⟶ B.left := hp'.lift (snd (Over.mk s') D.P.A).left (fst (Over.mk s') D.P.A).left
    ((Over.w (snd (Over.mk s') D.P.A)).trans (Over.w (fst (Over.mk s') D.P.A)).symm)
  obtain ⟨t, ht⟩ := exists_powSec hL θ (i ≫ p) 1 (LB.pullGen D.P.L _ _ ω i) (pullGen_isGen _ _ _ _ hω _)
    (fun _ : Fin 1 => (snd (Over.mk s') D.P.A).left) (fun _ => 1) (fun U _ h => by
      rw [Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_two]
      show (h ((i ≫ p) ≫ 𝟙 _) ^ (1 : ℤ)) ^ 1 * (h (i ≫ p') ^ (1 : ℤ) * h (i ≫ p) ^ (-1 : ℤ)) = _
      rw [hp'.lift_fst, Category.comp_id, pow_one, zpow_one, zpow_neg_one, mul_comm (h _ ^ (1 : ℤ)),
        mul_inv_cancel_left])
  obtain ⟨c, hc⟩ := hθ K s' t
  refine ⟨c, fun y z J hJ => ?_⟩
  let x : Over.mk s' ⟶ D.P.A := Over.homMk (y.left ≫ p') (by
    rw [Category.assoc, hp'.w, ← Category.assoc, Over.w y]; exact Category.id_comp _)
  let r : (𝟙_ (Over (Sp K))).left ⟶ (Over.mk s' ⊗ D.P.A).left := (lift (𝟙 (Over.mk s')) x).left
  have e₁ : r ≫ (fst (Over.mk s') D.P.A).left = (𝟙_ (Over (Sp K))).hom :=
    congrArg (fun q => q.left) (lift_fst (𝟙 (Over.mk s')) x)
  have e₂ : r ≫ (snd (Over.mk s') D.P.A).left = y.left ≫ p' := congrArg (fun q => q.left) (lift_snd (𝟙 (Over.mk s')) x)
  have e₃ : r ≫ i = y.left := hp'.hom_ext (by rw [Category.assoc, hp'.lift_fst, e₂])
    (by rw [Category.assoc, hp'.lift_snd, Over.w y]; exact e₁)
  have q := ht _ r z J hJ
  rw [val_pull hJ, ← Category.assoc, e₃, pow_one] at q
  exact q.symm.trans ((hc _ r z J hJ).trans (congrArg₂ (fun q q' => gs q z ⊤ c * sval θ q' z J) e₁ e₂))
end GlobalTheory.Poinc.Sep.ConjPt
