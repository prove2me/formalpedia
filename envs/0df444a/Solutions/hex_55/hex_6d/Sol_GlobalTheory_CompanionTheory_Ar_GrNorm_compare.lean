-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GrNorm.compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:08:48.883727+00:00
-- url     : https://prove2.me/submissions/2388bfb5-6698-461d-be2e-1c6dd38920a9

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_9c.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimesStatement
import Definitions.hex_3f.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeHermitianFormExistsStatement
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
import Definitions.hex_1c.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeRegularAtLocalPointStatement
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtSmul
import Definitions.hex_15.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPolAVGenericFibre
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_04.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorFlag
import Theorems.hex_a0.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_GrNorm_exists_coeff_of_mem_flagStep
import Theorems.hex_98.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_GrNorm_coeff_eq_of_li
import Theorems.hex_01.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_GrNorm_frame_change
import Theorems.hex_97.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_GrNorm_sqrt_ratio_conj
import Theorems.hex_6c.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_GrNorm_val_sum
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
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
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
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
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GrNorm
open scoped ComplexOrder Matrix
variable {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E] {r : ℕ} {V : Type} [AddCommGroup V]
  [Module ℂ V]
variable {A : Subring Ω} {φ : A →+* ℂ} {Lm : Submodule A E} {val : E → V}
namespace GlobalTheory.CompanionTheory.Ar.GrNorm
theorem _root_.solution (h0 : val 0 = 0) (hadd : ∀ e ∈ Lm, ∀ e' ∈ Lm, val (e + e') = val e + val e')
    (hsm : ∀ a : A, ∀ e ∈ Lm, val ((a : Ω) • e) = φ a • val e) (h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    {b₀ b b' : Fin r → E} (hb₀ : LinearIndependent Ω b₀) (hb : LinearIndependent Ω b)
    (hb' : LinearIndependent Ω b') (hbL : ∀ k, b k ∈ Lm)
    (hs : Submodule.span A (Set.range b) = Submodule.span A (Set.range b'))
    (hf : ∀ s, flagStep Ω b s = flagStep Ω b₀ s) (hf' : ∀ s, flagStep Ω b' s = flagStep Ω b₀ s) (i : Fin r)
    {t t' : Ω} (h1 : b i - t • b₀ i ∈ flagStep Ω b₀ i) (h2 : b' i - t' • b₀ i ∈ flagStep Ω b₀ i) :
    ∃ a : A, IsUnit a ∧ (a : Ω) * t = t' ∧
      Real.sqrt (leadMinor (gramOf h val b') (i + 1) / leadMinor (gramOf h val b') i) =
        ‖φ a‖ * Real.sqrt (leadMinor (gramOf h val b) (i + 1) / leadMinor (gramOf h val b) i) := by
  classical
  obtain ⟨P, hP, hP0, hPu⟩ := frame_change A hb hb' hs fun s => (hf s).trans (hf' s).symm
  let C : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun l k => φ (P l k)
  have hval : ∀ k, val (b' k) = ∑ l, C l k • val (b l) := fun k => by
    rw [hP k]
    exact val_sum h0 hadd hsm hbL (fun l => P l k) Finset.univ
  have hG : gramOf h val b' = Cᴴ * gramOf h val b * C := by
    ext p q
    simp only [gramOf, Matrix.of_apply, hval, Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum,
      LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, Finset.sum_mul, Complex.star_def,
      RingHom.id_apply, smul_eq_mul, map_smulₛₗ]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hC : ∀ l k, k < l → C l k = 0 := fun l k hkl => by simp [C, hP0 l k hkl]
  have hd : ∀ k, C k k ≠ 0 := fun k => ((hPu k).map φ).ne_zero
  refine ⟨P i i, hPu i, ?_, ?_⟩
  · have m1 : b' i - (P i i : Ω) • b i ∈ flagStep Ω b₀ i := by
      have e : b' i - (P i i : Ω) • b i = ∑ l ∈ Finset.univ.erase i, (P l i : Ω) • b l := by
        rw [hP i, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        abel
      rw [e]
      refine Submodule.sum_mem _ fun l hl => ?_
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hl) with hli | hli
      · exact Submodule.smul_mem _ _ (hf i ▸ Submodule.subset_span ⟨l, hli, rfl⟩)
      · rw [hP0 l i hli]
        simp
    have m2 : (t' - (P i i : Ω) * t) • b₀ i ∈ flagStep Ω b₀ i := by
      have e : (t' - (P i i : Ω) * t) • b₀ i =
          (b' i - (P i i : Ω) • b i) - (b' i - t' • b₀ i) + (P i i : Ω) • (b i - t • b₀ i) := by
        simp only [sub_smul, smul_sub, mul_smul]
        abel
      rw [e]
      exact add_mem (sub_mem m1 h2) (Submodule.smul_mem _ _ h1)
    obtain ⟨d, hd0, hx⟩ := exists_coeff_of_mem_flagStep m2
    have e2 : (Pi.single i (t' - (P i i : Ω) * t) : Fin r → Ω) = d :=
      coeff_eq_of_li hb₀ (by rw [← hx]; simp [Pi.single_apply, ite_smul])
    have e3 := congrFun e2 i
    rw [Pi.single_eq_same, hd0 i le_rfl] at e3
    exact (sub_eq_zero.1 e3).symm
  · rw [hG]
    exact sqrt_ratio_conj _ C hC hd i
end GlobalTheory.CompanionTheory.Ar.GrNorm
