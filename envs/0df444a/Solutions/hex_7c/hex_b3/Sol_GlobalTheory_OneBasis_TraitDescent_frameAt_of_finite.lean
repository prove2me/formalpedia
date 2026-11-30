-- Prove2me | solution 1 for GlobalTheory.OneBasis.TraitDescent.frameAt_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:09:36.662036+00:00
-- url     : https://prove2.me/submissions/03c6eb60-e8d6-4618-9e55-6543a3fb34d6

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_0b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMoveMap
import Definitions.hex_3d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TraitSectionBasisDescendsFiniteDvrExtension
import Theorems.hex_46.hex_ed.Thm_GlobalTheory_OneBasis_TraitDescent_exists_basis_of_square
import Theorems.hex_f0.hex_cd.Thm_GlobalTheory_OneBasis_TraitDescent_exists_basis_dvr
import Theorems.hex_4b.hex_76.Thm_GlobalTheory_OneBasis_TraitDescent_sec_span
import Theorems.hex_df.hex_c7.Thm_GlobalTheory_OneBasis_TraitDescent_basis_iff
import Theorems.hex_f6.hex_7e.Thm_GlobalTheory_OneBasis_TraitDescent_lin_one_iff
import Theorems.hex_a8.hex_47.Thm_GlobalTheory_OneBasis_TraitDescent_pb_pb
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_51.hex_6c.Thm_GlobalTheory_ThetaSpecialise_sec_indep
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.TraitDescent
open GlobalTheory.FieldBaseChange GlobalTheory.ThetaSpecialise TopologicalSpace
namespace GlobalTheory.OneBasis.TraitDescent
theorem _root_.solution : ∀ (Z : Scheme.{0}) (G : Over Z) (L : LB G.left), Flat G.hom → L.IsLB → ∀ (N : ℕ) (K : Type) [Field K] (x : Sp K ⟶ Z) (W W' : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [CommRing W'] [IsDomain W'] [IsDiscreteValuationRing W'] (io : W →+* W') (io' : FractionRing W →+* FractionRing W'), io.Finite → (∀ y, io' (algebraMap W _ y) = algebraMap W' _ (io y)) → ∀ (gam : K →+* FractionRing W) (χ : Sp W ⟶ Z) (h : spMap gam ≫ x = jK W ≫ χ) (h' : spMap (io'.comp gam) ≫ x = jK W' ≫ spMap io ≫ χ) (n : ℕ) (f : Fin n → LB.Sec (LPow G L (N : ℤ) (Over.mk x))), FrameAt G L N x (io'.comp gam) (spMap io ≫ χ) h' f → FrameAt G L N x gam χ h f := by
  intro Z G L hG hL N K _ x W W' _ _ _ _ _ _ io io' hf hr gam χ h h' n f ⟨b', hb', hs⟩
  have hio : Function.Injective io := fun y z e => IsFractionRing.injective W (FractionRing W)
    (io'.injective (by rw [hr, hr, e]))
  obtain ⟨m, β, u, v, hu, huv, hβ, hi⟩ := exists_basis_dvr io hio hf
  have hr' : io'.comp (algebraMap W _) = (algebraMap W' _).comp io := RingHom.ext hr
  have e₁ : spMap io' ≫ jK W ≫ χ = jK W' ≫ spMap io ≫ χ := by
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, hr']
  have e₂ : spMap ((algebraMap W' (FractionRing W')).comp io) ≫ χ = jK W' ≫ spMap io ≫ χ := by
    rw [← Category.assoc, ← Spec.map_comp]; rfl
  have hi' : ∀ a : Fin m → FractionRing W, ∑ k, io' (a k) * algebraMap W' _ (β k) = 0 → ∀ k, a k = 0 := fun a ha k => by
    obtain ⟨r, hr₀⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors W) a
    choose c hc using hr₀
    have := hi c (IsFractionRing.injective W' (FractionRing W') (by
      simp only [map_sum, map_mul, ← hr, hc, Algebra.smul_def, _root_.mul_assoc]
      rw [← Finset.mul_sum, ha, mul_zero, map_zero])) k
    have e := hc k
    rw [this, map_zero, Algebra.smul_def] at e
    exact (mul_eq_zero.1 e.symm).resolve_left
      ((map_ne_zero_iff _ (IsFractionRing.injective W _)).2 (nonZeroDivisors.coe_ne_zero r))
  obtain ⟨b, h₁, h₂⟩ := exists_basis_of_square (pb G L N io (χ := χ) rfl)
    (pb G L N (algebraMap W (FractionRing W)) (χ := χ) (χ' := jK W ≫ χ) rfl) (pb G L N io' e₁)
    (pb G L N (algebraMap W' (FractionRing W')) (χ := spMap io ≫ χ) (χ' := jK W' ≫ spMap io ≫ χ) rfl) hr hio
    (fun t => (pb_pb hL _ _ _ _ _ e₂ rfl t).trans (pb_pb hL _ _ _ _ _ e₂ hr'.symm t).symm)
    ((injective_iff_map_eq_zero _).2 fun t ht => sec_indep
      (whisker_pb G (algebraMap W' (FractionRing W')) rfl) _ _ (fun _ : Fin 1 => (1 : FractionRing W'))
      (fun a ha i => by
        rw [Fin.sum_univ_one, _root_.mul_one] at ha
        rw [Subsingleton.elim i 0]
        exact IsFractionRing.injective W' (FractionRing W') (ha.trans (map_zero _).symm)) (fun _ => t)
      (by rw [Fin.sum_univ_one, one_smul]; exact ht) 0)
    β u v hu huv hβ (sec_span (whisker_pb G io rfl) β hi hβ _ _ hL) (sec_indep (whisker_pb G io rfl) _ _ β hi)
    (sec_indep (whisker_pb G io' e₁) _ _ _ hi') b' (fun i => pb G L N gam h (f i))
    (fun i => by
      obtain ⟨s, s₁, s₂⟩ := hs i
      exact ((lin_one_iff hL _ _ _ _).1 s₂).symm.trans (((lin_one_iff hL _ _ _ _).1 s₁).trans
        (pb_pb hL _ _ _ _ _ _ rfl _).symm))
    ((basis_iff hL b').1 hb')
  exact ⟨b, (basis_iff hL b).2 h₂, fun i => ⟨pb G L N gam h (f i), (lin_one_iff hL _ _ _ _).2 rfl,
    (lin_one_iff hL _ _ _ _).2 (h₁ i).symm⟩⟩
end GlobalTheory.OneBasis.TraitDescent
