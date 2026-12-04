-- Prove2me | solution 1 for GlobalTheory.EighthPower.existsUnique_label
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:59:39.877273+00:00
-- url     : https://prove2.me/submissions/3bb19495-664f-4a70-9927-1508428320ee

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_fa.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfUnimodular
import Definitions.hex_28.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxes
import Definitions.hex_d3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleFormBundlePowerOfPosDef
import Definitions.hex_29.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenOfIsLocallyNoetherian
import Definitions.hex_3a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SmoothIsMultiplicative
import Definitions.hex_14.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsSharpAndPrim
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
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
open GlobalTheory GlobalTheory.EighthPower
open MatrixBundle CechPic
namespace GlobalTheory.EighthPower
theorem _root_.solution {H Λ I : Type} [CommGroup H] [AddCommGroup Λ] {m k : ℕ} [NeZero k]
    (bas : (Fin m → ℤ) ≃ₗ[ℤ] (I → Λ)) (l : Λ → H) (hl : ∀ a b, l (a + b) = l a * l b)
    (hk : ∀ a, l a = 1 ↔ ∃ b, a = k • b) (a : I → Λ) :
    ∃! c : Fin m → ZMod k, ∀ u, ∏ i, l (bas (Pi.single i 1) u) ^ (c i).val = l (a u) := by
  let F : Λ →+ Additive H := AddMonoidHom.mk' (fun a => Additive.ofMul (l a)) fun a b => congrArg _ (hl a b)
  have e : ∀ (n : Fin m → ℕ) u, ∏ i, l (bas (Pi.single i 1) u) ^ n i = l (bas (fun i => (n i : ℤ)) u) := fun n u => by
    have : (fun i => (n i : ℤ)) = ∑ i, n i • (Pi.single i 1 : Fin m → ℤ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [this, map_sum, Finset.sum_apply]
    refine Eq.trans ?_ (congrArg Additive.toMul (map_sum F _ _)).symm
    rw [toMul_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_nsmul, Pi.smul_apply, map_nsmul]
    rfl
  have eq : ∀ a a', l a = l a' ↔ ∃ b, a - a' = k • b := fun a a' => by
    rw [← hk, ← div_eq_one]
    exact Eq.congr_left (congrArg Additive.toMul (map_sub F a a')).symm
  have iff : ∀ c : Fin m → ZMod k, (∀ u, ∏ i, l (bas (Pi.single i 1) u) ^ (c i).val = l (a u)) ↔
      c = fun i => ((bas.symm a i : ℤ) : ZMod k) := fun c => by
    simp only [e, eq]
    constructor
    · intro h
      choose b hb using h
      have h₁ : (fun i => ((c i).val : ℤ)) - bas.symm a = k • bas.symm b := by
        apply bas.injective
        rw [map_sub, map_nsmul, bas.apply_symm_apply, bas.apply_symm_apply]
        exact funext hb
      funext i
      have h₂ := congrArg (fun z : ℤ => (z : ZMod k)) (congrFun h₁ i)
      simpa [sub_eq_zero] using h₂
    · rintro rfl u
      have : ∀ i, ∃ w : ℤ, ((((bas.symm a i : ℤ) : ZMod k).val : ℤ)) - bas.symm a i = k * w := fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ k).1 (by simp)
      choose w hw using this
      have h₁ : (fun i => ((((bas.symm a i : ℤ) : ZMod k).val : ℤ))) - bas.symm a = k • w := funext fun i => by
        simpa using hw i
      have h₂ := congrArg bas h₁
      rw [map_sub, map_nsmul, bas.apply_symm_apply] at h₂
      exact ⟨bas w u, congrFun h₂ u⟩
  exact ⟨_, (iff _).2 rfl, fun c hc => (iff c).1 hc⟩
end GlobalTheory.EighthPower
