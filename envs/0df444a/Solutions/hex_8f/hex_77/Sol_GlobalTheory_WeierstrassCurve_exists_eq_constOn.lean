-- Prove2me | solution 1 for GlobalTheory.WeierstrassCurve.exists_eq_constOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:47:04.004741+00:00
-- url     : https://prove2.me/submissions/6ddbdd30-e11a-4a54-ab6a-c04e70795ebb

import Mathlib
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_54.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_SpecMapAwayFnEquivAwayChart
import Definitions.hex_52.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulOriginSec
import Theorems.hex_9e.hex_94.Thm_GlobalTheory_WeierstrassCurve_resG_originOpen_injective
import Theorems.hex_ea.hex_77.Thm_GlobalTheory_WeierstrassCurve_evalPt_zero_constOn
import Theorems.hex_d1.hex_d9.Thm_GlobalTheory_WeierstrassCurve_evalPt_zero_originCofactor
import Theorems.hex_39.hex_1b.Thm_GlobalTheory_WeierstrassCurve_originValue_originParam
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
import Theorems.hex_b8.hex_fe.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_algebraMap
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originW
import Theorems.hex_4c.hex_dc.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originZ
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_58.hex_0d.Thm_GlobalTheory_WeierstrassCurve_ratioOn_mul_ratioOn
import Theorems.hex_45.hex_d9.Thm_GlobalTheory_WeierstrassCurve_resG_ratioOn
import Theorems.hex_38.hex_8a.Thm_GlobalTheory_coeff_eq_zero_of_simple_pole
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
theorem _root_.solution (f₀ : Γ(scheme W, originOpen W)) (f₁ : Γ(scheme W, coordOpen W 2))
    (h : resG _ inf_le_left f₀ = (originUnit W : Γ(scheme W, originOpen W ⊓ coordOpen W 2)) *
      resG _ inf_le_right f₁) :
    ∃ c : R, f₀ = constOn W _ c * originParam W ∧ f₁ = constOn W _ c := by
  obtain ⟨b, rfl⟩ := (affineFnEquiv W).surjective f₁
  obtain ⟨p, q, rfl⟩ := WeierstrassCurve.Affine.CoordinateRing.exists_smul_basis_eq b
  have h₀ : originOpen W ⊓ coordOpen W 2 ≤ originOpen W := inf_le_left
  have h₁ : originOpen W ⊓ coordOpen W 2 ≤ coordOpen W 1 := h₀.trans (originOpen_le W)
  have h₂ : originOpen W ⊓ coordOpen W 2 ≤ coordOpen W 2 := inf_le_right
  set z := ratioOn W _ 1 h₁ 0 with hz
  set x := ratioOn W _ 2 h₂ 0 with hx
  set y := ratioOn W _ 2 h₂ 1 with hy
  set u := originCofactor W _ h₁ with hu
  have ey : z ^ 3 * y = u := by
    rw [hz, ← ratioOn_mul_originCofactor, mul_right_comm, ratioOn_mul_ratioOn, ratioOn_self, one_mul]
  have ex : z ^ 2 * x = u := by
    refine (isUnit_ratioOn_one_zero h₀ h₂).mul_left_cancel ?_
    rw [← mul_assoc, ← pow_succ', ← ratioOn_mul_originCofactor, mul_right_comm, ratioOn_mul_ratioOn]
  let ψ : W.toAffine.CoordinateRing →+* _ := (resG _ h₂).comp (affineFnEquiv W).toRingHom
  have hψ : ∀ p : Polynomial R, ψ (WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine
      (Polynomial.C p)) = ∑ i ∈ p.support, constOn W _ (p.coeff i) * x ^ i := fun p => by
    have : (ψ.comp (WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine)).comp Polynomial.C =
        Polynomial.eval₂RingHom (constOn W _) x := by
      refine Polynomial.ringHom_ext (fun r => ?_) ?_
      · rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        exact (congrArg (resG _ h₂) (affineFnEquiv_algebraMap W r)).trans (resG_constOn h₂ r)
      · rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        exact congrArg (resG _ h₂) (affineFnEquiv_affineX W)
    exact (RingHom.congr_fun this p).trans (Polynomial.eval₂_eq_sum.trans (Polynomial.sum_def _ _))
  have hψy : ψ (WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine Polynomial.X) = y :=
    congrArg (resG _ h₂) (affineFnEquiv_affineY W)
  have key := coeff_eq_zero_of_simple_pole (constOn W (originOpen W)) (resG _ h₀)
    (resG_originOpen_injective W) (originValue W) (evalPt_zero_constOn _) (originParam W)
    (originValue_originParam W) (Sum.elim (fun i => 2 * i) (fun i => 2 * i + 3))
    (by rintro (i | i) (j | j) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e <;>
      (congr 1; omega))
    (Sum.elim (fun i => x ^ i) (fun i => x ^ i * y))
    (Sum.elim (fun i => originCofactor W _ (originOpen_le W) ^ i)
      (fun i => originCofactor W _ (originOpen_le W) ^ (i + 1)))
    (by
      rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
        rw [map_pow, resG_originCofactor, resG_ratioOn, ← hz, ← hu]
      · rw [← ex]; ring
      · rw [pow_succ u]
        nth_rw 2 [← ey]
        rw [← ex]; ring)
    (by rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
      rw [map_pow, evalPt_zero_originCofactor, one_pow])
    (Sum.elim p.coeff q.coeff) (p.support.disjSum q.support) f₀ (by
      rw [h, Finset.sum_disjSum]
      refine congrArg₂ (· * ·) rfl (Eq.symm ?_)
      change ψ _ = _
      rw [map_add, WeierstrassCurve.Affine.CoordinateRing.smul,
        WeierstrassCurve.Affine.CoordinateRing.smul, mul_one, map_mul, hψ, hψ, hψy, Finset.sum_mul]
      simp only [Sum.elim_inl, Sum.elim_inr, resG_constOn, mul_assoc])
  have hq : q = 0 := by
    ext i
    by_contra hi
    exact hi (key (.inr i) (Finset.inr_mem_disjSum.2 (Polynomial.mem_support_iff.2 hi))
      (by simp only [Sum.elim_inr]; omega))
  have hp : p = Polynomial.C (p.coeff 0) := by
    ext i
    rcases i with _ | i
    · simp
    · rw [Polynomial.coeff_C_succ]
      by_contra hi
      exact hi (key (.inl (i + 1)) (Finset.inl_mem_disjSum.2 (Polynomial.mem_support_iff.2 hi))
        (by simp only [Sum.elim_inl]; omega))
  have e₁ : affineFnEquiv W (p • (1 : W.toAffine.CoordinateRing) +
      q • WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine Polynomial.X) =
      constOn W _ (p.coeff 0) := by
    rw [hq, zero_smul, add_zero, WeierstrassCurve.Affine.CoordinateRing.smul, mul_one]
    conv_lhs => rw [hp]
    exact affineFnEquiv_algebraMap W _
  refine ⟨p.coeff 0, resG_originOpen_injective W ?_, e₁⟩
  rw [h, e₁, map_mul, resG_constOn, resG_constOn, mul_comm]
  rfl
end GlobalTheory.WeierstrassCurve
