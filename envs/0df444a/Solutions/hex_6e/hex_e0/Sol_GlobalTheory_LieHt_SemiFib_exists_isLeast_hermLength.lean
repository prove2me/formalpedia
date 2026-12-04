-- Prove2me | solution 1 for GlobalTheory.LieHt.SemiFib.exists_isLeast_hermLength
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:42:34.749508+00:00
-- url     : https://prove2.me/submissions/85a591a3-cad8-42a8-9ae4-a017e190147d

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_1c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LinearIndependentOfIsLieBasis
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_13.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLeastHermLength
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_40.hex_e9.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_continuousOn
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.LieHt GlobalTheory.LieHt.SemiFib
variable {K : Type} [Field K] [NumberField K] (F : SemiFib K)
namespace GlobalTheory.LieHt.SemiFib
theorem _root_.solution {g : ℕ} (hg : 0 < g) (Λ : Submodule ℤ (Fin g → ℂ)) [hd : DiscreteTopology Λ]
    (hfull : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤) {Hm : Matrix (Fin g) (Fin g) ℂ}
    (hp : ∀ z : Fin g → ℂ, z ≠ 0 → 0 < (z ⬝ᵥ Hm.mulVec (star z)).re) :
    ∃ t : ℝ, IsLeast {t | ∃ z ∈ Λ, z ≠ 0 ∧ t = √(hermForm Hm z z).re} t ∧ 0 < t := by
  set q : (Fin g → ℂ) → ℝ := fun z => (hermForm Hm z z).re with hq
  have hqc : Continuous q := by
    simp only [hq, hermForm, dotProduct, Matrix.mulVec]
    fun_prop
  have hsm : ∀ (c : ℝ) (z : Fin g → ℂ), q (c • z) = c ^ 2 * q z := fun c z => by
    simp only [hq, hermForm, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, star_smul, star_trivial]
    simp [Complex.smul_re]
    ring
  haveI : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  obtain ⟨z₁, hz₁, hmin⟩ := (isCompact_sphere (0 : Fin g → ℂ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hqc.continuousOn
  have hz₁0 : z₁ ≠ 0 := by
    rintro rfl
    simp at hz₁
  have hm : 0 < q z₁ := hp z₁ hz₁0
  have hlow : ∀ z : Fin g → ℂ, ‖z‖ ^ 2 * q z₁ ≤ q z := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [hq, hermForm]
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h1 : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : Fin g → ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn, inv_mul_cancel₀ hn.ne']
    have h2 : q z₁ ≤ q (‖z‖⁻¹ • z) := hmin h1
    rw [hsm] at h2
    have h3 : q z = ‖z‖ ^ 2 * ((‖z‖⁻¹) ^ 2 * q z) := by
      rw [← _root_.mul_assoc, ← mul_pow, mul_inv_cancel₀ hn.ne', one_pow, _root_.one_mul]
    rw [h3]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  obtain ⟨z₀, hz₀, hz₀0⟩ : ∃ z ∈ Λ, z ≠ 0 := by
    by_contra! h
    have h2 : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) ≤ ⊥ := by
      rw [Submodule.span_le]
      intro z hz
      simp [h z hz]
    rw [hfull, top_le_iff] at h2
    exact bot_ne_top h2
  set T : Set (Fin g → ℂ) := {z | z ∈ Λ ∧ z ≠ 0 ∧ q z ≤ q z₀} with hT
  have hclosed : IsClosed (Λ : Set (Fin g → ℂ)) := by
    haveI : DiscreteTopology Λ.toAddSubgroup := hd
    exact AddSubgroup.isClosed_of_discrete (H := Λ.toAddSubgroup)
  have hdisc : _root_.IsDiscrete (Λ : Set (Fin g → ℂ)) := isDiscrete_iff_discreteTopology.2 hd
  have hfin : T.Finite := by
    refine (Metric.finite_isBounded_inter_isClosed hdisc (Metric.isBounded_closedBall (x := (0 : Fin g → ℂ))
      (r := √(q z₀ / q z₁))) hclosed).subset fun z hz => ⟨?_, hz.1⟩
    rw [mem_closedBall_zero_iff]
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hm]
    exact (hlow z).trans hz.2.2
  obtain ⟨a, ha, hamin⟩ := Set.exists_min_image T q hfin ⟨z₀, hz₀, hz₀0, le_rfl⟩
  refine ⟨√(q a), ⟨⟨a, ha.1, ha.2.1, rfl⟩, ?_⟩, Real.sqrt_pos.2 (hp a ha.2.1)⟩
  rintro t ⟨z, hz, hz0, rfl⟩
  refine Real.sqrt_le_sqrt ?_
  by_cases hle : q z ≤ q z₀
  · exact hamin z ⟨hz, hz0, hle⟩
  · exact (ha.2.2.trans (not_le.1 hle).le)
end GlobalTheory.LieHt.SemiFib
