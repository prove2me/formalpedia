-- Prove2me | solution 1 for GlobalTheory.SiegelPower.existsUnique_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:30:38.088959+00:00
-- url     : https://prove2.me/submissions/80f3f254-bb43-4d5c-8c37-235ec018b00a

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_e7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaOfTranslDiff
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_2c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxesStatement
import Definitions.hex_38.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleFormBundlePowerOfPosDefStatement
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_02.hex_84.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaObjectEighthPowerPrincipalSiegel
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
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
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.SiegelPower
open GlobalTheory.CechPic
variable {Γ M : Type*} [CommGroup Γ] [AddCommGroup M] {B : Γ → Γ → M}
  (hB : ∀ x x' y, B (x * x') y = B x y + B x' y) (hs : ∀ x y, B x y = B y x)
variable {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ)
namespace GlobalTheory.SiegelPower
theorem _root_.solution {Λ I : Type} [AddCommGroup Λ] {m k : ℕ} (hk : k ≠ 0) (l : Λ → Γ)
    (add : ∀ a b, l (a + b) = l a * l b) (ker : ∀ a, l a = 1 ↔ ∃ b, a = k • b)
    (onto : ∀ y : Γ, y ^ k = 1 → ∃ a, l a = y) (bas : (Fin m → ℤ) ≃ₗ[ℤ] (I → Λ)) (y : I → Γ) (hy : ∀ u, y u ^ k = 1) :
    ∃! c : Fin m → ZMod k, ∀ u, ∏ i, l (bas (Pi.single i 1) u) ^ (c i).val = y u := by
  haveI : NeZero k := ⟨hk⟩
  let F : Λ →+ Additive Γ := AddMonoidHom.mk' (fun a => Additive.ofMul (l a)) fun a b => by rw [add, ofMul_mul]
  have hF : ∀ a b, l a = l b ↔ ∃ e, a - b = k • e := fun a b => by
    rw [← ker]
    show F a = F b ↔ F (a - b) = 0
    rw [map_sub, sub_eq_zero]
  have e : ∀ (c : Fin m → ℕ) u, ∏ i, l (bas (Pi.single i 1) u) ^ c i = l (bas (fun i => (c i : ℤ)) u) := fun c u => by
    have h₁ : (fun i => (c i : ℤ)) = ∑ i, c i • (Pi.single i 1 : Fin m → ℤ) := by
      ext j
      simp [Pi.single_apply]
    apply Additive.ofMul.injective
    show _ = F _
    rw [h₁, map_sum, Finset.sum_apply, map_sum, ofMul_prod]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_nsmul, Pi.smul_apply, map_nsmul, ofMul_pow]
    rfl
  choose a ha using fun u => onto (y u) (hy u)
  refine ⟨fun i => (bas.symm a i : ZMod k), fun u => ?_, fun c hc => ?_⟩
  · have : ∀ i, ∃ d : ℤ, ((bas.symm a i : ZMod k).val : ℤ) - bas.symm a i = k * d := fun i =>
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ k).1 (by simp)
    choose d hd using this
    rw [e, ← ha, hF]
    refine ⟨bas d u, ?_⟩
    have h₂ : (fun i => ((bas.symm a i : ZMod k).val : ℤ)) - bas.symm a = k • d := by
      ext i
      simpa using hd i
    have h₃ := congrFun (congrArg bas h₂) u
    rwa [map_sub, map_nsmul, LinearEquiv.apply_symm_apply] at h₃
  · choose d hd using fun u => (hF _ _).1 (((e _ u).symm.trans (hc u)).trans (ha u).symm)
    have h₂ : (fun i => ((c i).val : ℤ)) - bas.symm a = k • bas.symm d := by
      apply bas.injective
      rw [map_sub, map_nsmul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      exact funext hd
    ext i
    have h₃ := congrArg (Int.cast : ℤ → ZMod k) (congrFun h₂ i)
    simpa [sub_eq_zero] using h₃
end GlobalTheory.SiegelPower
