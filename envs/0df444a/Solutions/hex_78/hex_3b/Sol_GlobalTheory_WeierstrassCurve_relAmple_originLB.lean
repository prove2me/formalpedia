-- Prove2me | solution 1 for GlobalTheory.WeierstrassCurve.relAmple_originLB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:52:23.654306+00:00
-- url     : https://prove2.me/submissions/3ac28247-924e-4546-9492-e272c4b728f8

import Mathlib
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_54.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_SpecMapAwayFnEquivAwayChart
import Definitions.hex_52.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulOriginSec
import Theorems.hex_86.hex_27.Thm_GlobalTheory_LB_exists_gs_finPowSec
import Theorems.hex_90.hex_b9.Thm_GlobalTheory_LB_nonzeroLocus_finPowSec
import Theorems.hex_00.hex_61.Thm_P2M_GlobalTheory_LB_eval_Hom_surjective_of_isPushout_66f0006efd65
import Theorems.hex_17.hex_b0.Thm_GlobalTheory_WeierstrassCurve_nonzeroLocus_coordSec
import Theorems.hex_fb.hex_48.Thm_GlobalTheory_WeierstrassCurve_gs_coordFn
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_36.hex_37.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineX
import Theorems.hex_d6.hex_3c.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineY
import Theorems.hex_02.hex_14.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_algebraMap
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_99.hex_ba.Thm_GlobalTheory_WeierstrassCurve_isAffineOpen_coordOpen
import Theorems.hex_b8.hex_fe.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_algebraMap
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originW
import Theorems.hex_4c.hex_dc.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originZ
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_d3.hex_2d.Thm_P2M_GlobalTheory_WeierstrassCurve_eval_Hom_ratio_surjective_5c7b75ab8910
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus RelAmple powOver)
open GlobalTheory.TangentOrigin GlobalTheory.LBGerm
open GlobalTheory
open GlobalTheory.WeierstrassCurve
open LB
variable {R : Type} [CommRing R] (W : WeierstrassCurve R)
namespace GlobalTheory.WeierstrassCurve
theorem _root_.solution : RelAmple (schemeOver W) (originLB W) := by
  intro U hU
  let ι := (toSpec W ⁻¹ᵁ U).ι
  have H : IsPullback ι (toSpec W ∣_ U) (toSpec W) U.ι := (isPullback_morphismRestrict _ U).flip
  have : IsAffine U := hU
  have : IsAffineHom ι := MorphismProperty.of_isPullback (P := @IsAffineHom) H.flip inferInstance
  let s : Fin 3 → (powOver (schemeOver W) (originLB W) U 3).Sec := fun j =>
    finPowSec (originLB_isLB W) (n := 2) (coordSec W j) ι
  have loc : ∀ j, nonzeroLocus (s j) = ι ⁻¹ᵁ coordOpen W j := fun j =>
    (nonzeroLocus_finPowSec _ _ _).trans (by rw [nonzeroLocus_coordSec])
  refine ⟨3, by norm_num, 2, s, top_le_iff.1 fun y _ => ?_, fun i => ⟨?_,
    fun j => (ι.appLE _ _ (loc i).le).hom (ratio W i j), fun j k => fn_ext fun y hy => ?_, ?_⟩⟩
  · rcases (coordOpen_one_sup_coordOpen_two W).ge (Set.mem_univ (ι y)) with h | h
    · exact Opens.mem_iSup.2 ⟨1, (loc 1).ge h⟩
    · exact Opens.mem_iSup.2 ⟨2, (loc 2).ge h⟩
  · rw [loc]
    exact (isAffineOpen_coordOpen W i).preimage ι
  · obtain ⟨v, hv⟩ := exists_gs_finPowSec (originLB_isLB W) (n := 2) ι y k hy.2
    have e := gs_coordFn ι y j (k := k 0) ((loc i).le hy.1) (Set.mem_iInter.1 hy.2 0)
    have e₁ := hv (coordSec W j)
    have e₂ := hv (coordSec W i)
    rw [powSecFn_coordSec] at e₁ e₂
    refine (gs_res _ y _ hy _).trans (e₁.trans (Eq.symm ((gs_mul _ y _ hy _ _).trans
      ((congrArg₂ (· * ·) ((gs_res _ y _ hy _).trans ((gs_appLE ι _ _ _ (𝟙 _) y hy.1 _).trans
        (by rw [Category.id_comp]))) ((gs_res _ y _ hy _).trans e₂)).trans ?_))))
    rw [e, mul_left_comm]
  · have po := (isIso_pushoutSection_iff H (US := ⊤) (UT := ⊤) (UX := coordOpen W i) le_top le_top
      (UY := nonzeroLocus (s i)) (by rw [loc]; simp)).1
      (isIso_pushoutSection_of_isAffineOpen H _ _ _ (isAffineOpen_top _) (isAffineOpen_top _)
        (isAffineOpen_coordOpen W i))
    exact eval₂Hom_surjective_of_isPushout po (Scheme.ΓSpecIso (.of R)).inv.hom (ratio W i)
      (eval₂Hom_ratio_surjective W i)
end GlobalTheory.WeierstrassCurve
