-- Prove2me | solution 1 for GlobalTheory.ZV.GraphSystem.mem_subring_of_local_inverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:53:43.011938+00:00
-- url     : https://prove2.me/submissions/59504bfc-e313-4386-b4ad-b214e5d7ac64

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_69.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSegreCoordinates
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_24.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MemSubringOfLocalInverse
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_2c.hex_ff.Thm_GlobalTheory_AmpleSpan_isUnit_gs_iff
import Theorems.hex_64.hex_aa.Thm_GlobalTheory_LBGerm_gs_pow
import Theorems.hex_45.hex_10.Thm_GlobalTheory_LBGerm_gs_zero
import Theorems.hex_47.hex_b3.Thm_GlobalTheory_LBGerm_isUnit_gs_iff
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_05.hex_16.Thm_P2M_GlobalTheory_AmpleSpan_gs_sub__06afbcf890e6
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
open GlobalTheory.ZV
noncomputable section
open GlobalTheory GlobalTheory.ZV GlobalTheory.ZV.GraphSystem
open GlobalTheory.CechPic GlobalTheory.EndOnTorsion GlobalTheory.AmpleSpan
variable {X Y Z : Scheme.{0}}
namespace GlobalTheory.ZV.GraphSystem
theorem _root_.solution {W V : Y.Opens} (hW : IsAffineOpen W) (hV : IsAffineOpen V) (le : V ≤ W)
    (S : Subring Γ(Y, V)) (hS : ∀ a, resG Y le a ∈ S)
    (loc : ∀ y ∈ W, ∃ (O : Y.Opens) (t : Γ(Y, O)) (u : Γ(Y, V)), y ∈ O ∧ u ∈ S ∧
      (∀ z ∈ W, z ∈ Y.basicOpen t → z ∈ V) ∧ ∀ z ∈ V, z ∈ O → gs (𝟙 Y) z _ u * gs (𝟙 Y) z _ t = 1)
    (b : Γ(Y, V)) : b ∈ S := by
  have key : ∀ y ∈ W, ∃ h : Γ(Y, W), y ∈ Y.basicOpen h ∧ ∃ n, resG Y le h ^ n * b ∈ S := fun y hy => by
    obtain ⟨O, t, u, hyO, hu, h1, h2⟩ := loc y hy
    obtain ⟨h, hle, hyh⟩ := hW.exists_basicOpen_le (V := O) ⟨y, hyO⟩ hy
    refine ⟨h, hyh, ?_⟩
    have hhW : Y.basicOpen h ≤ W := Y.basicOpen_le h
    haveI := hW.isLocalization_basicOpen h
    obtain ⟨l, a₀, ha₀⟩ := IsLocalization.Away.surj h (resG Y hle t)
    have ha₀' : resG Y hle t * resG Y hhW h ^ l = resG Y hhW a₀ := ha₀
    have g₀ : ∀ z ∈ Y.basicOpen h, gs (𝟙 Y) z _ t * gs (𝟙 Y) z _ h ^ l = gs (𝟙 Y) z _ a₀ := fun z hz => by
      have e := congrArg (gs (𝟙 Y) z _) ha₀'
      rwa [gs_mul _ z _ hz, LBGerm.gs_pow _ z _ hz, gs_res _ z _ hz, gs_res _ z _ hz, gs_res _ z _ hz] at e
    have hc : Y.basicOpen (h * a₀) ≤ V := fun z hz => by
      rw [Y.basicOpen_mul] at hz
      refine h1 z (hhW hz.1) ((isUnit_gs_iff (𝟙 Y) z _ (hle hz.1) t).1 ?_)
      exact isUnit_of_mul_isUnit_left ((g₀ z hz.1).symm ▸ (isUnit_gs_iff (𝟙 Y) z _ (hhW hz.1) a₀).2 hz.2)
    have hc' : ∀ z ∈ V, z ∈ Y.basicOpen h → z ∈ Y.basicOpen (h * a₀) := fun z hz hzh => by
      rw [Y.basicOpen_mul]
      refine ⟨hzh, (isUnit_gs_iff (𝟙 Y) z _ (hhW hzh) a₀).1 ?_⟩
      rw [← g₀ z hzh]
      exact (IsUnit.of_mul_eq_one_right _ (h2 z hz (hle hzh))).mul
        (((isUnit_gs_iff (𝟙 Y) z _ (hhW hzh) h).2 hzh).pow l)
    have hcW : Y.basicOpen (h * a₀) ≤ W := Y.basicOpen_le _
    haveI := hW.isLocalization_basicOpen (h * a₀)
    obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj (h * a₀) (resG Y hc b)
    have ha' : resG Y hc b * resG Y hcW (h * a₀) ^ m = resG Y hcW a := ha
    obtain ⟨k, hk⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isAffineOpen Y hV
      (resG Y le h ^ (m + l * m) * b - resG Y le a * u ^ m) (resG Y le h) (fn_ext fun z hz => by
        have hz' : z ∈ V ⊓ Y.basicOpen h := (Y.basicOpen_res h (homOfLE le).op).le hz
        have hzc := hc' z hz'.1 hz'.2
        have e := congrArg (gs (𝟙 Y) z _) ha'
        rw [gs_mul _ z _ hzc, LBGerm.gs_pow _ z _ hzc, gs_res _ z _ hzc, gs_res _ z _ hzc, gs_res _ z _ hzc,
          gs_mul _ z _ (le hz'.1), ← g₀ z hz'.2] at e
        refine (gs_res (𝟙 Y) z (Y.basicOpen_le _) hz _).trans (Eq.trans ?_ (LBGerm.gs_zero _ z _ hz).symm)
        rw [gs_sub' _ z _ hz'.1, gs_mul _ z _ hz'.1, gs_mul _ z _ hz'.1, LBGerm.gs_pow _ z _ hz'.1,
          LBGerm.gs_pow _ z _ hz'.1, gs_res _ z _ hz'.1, gs_res _ z _ hz'.1, ← e]
        have e2 := congrArg (· ^ m) (h2 z hz'.1 (hle hz'.2))
        simp only [mul_pow, one_pow] at e2
        simp only [mul_pow, pow_add, pow_mul]
        linear_combination (-(gs (𝟙 Y) z _ h ^ m * (gs (𝟙 Y) z _ h ^ l) ^ m * gs (𝟙 Y) z _ b)) * e2)
    refine ⟨k + (m + l * m), ?_⟩
    have : resG Y le h ^ (k + (m + l * m)) * b = resG Y le h ^ k * (resG Y le a * u ^ m) := by
      rw [pow_add]; linear_combination hk
    rw [this]
    exact S.mul_mem (S.pow_mem (hS h) k) (S.mul_mem (hS a) (S.pow_mem hu m))
  letI : Algebra Γ(Y, W) Γ(Y, V) := (resG Y le).toAlgebra
  let N : Submodule Γ(Y, W) Γ(Y, V) :=
    { carrier := S
      add_mem' := S.add_mem
      zero_mem' := S.zero_mem
      smul_mem' := fun c x hx => S.mul_mem (hS c) hx }
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem N {h | ∃ n, resG Y le h ^ n * b ∈ S} ?_ b ?_
  · rw [← hW.self_le_iSup_basicOpen_iff]
    intro y hy
    obtain ⟨h, hyh, hn⟩ := key y hy
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨h, hn⟩, hyh⟩
  · rintro ⟨h, n, hn⟩
    refine ⟨n, ?_⟩
    rw [← map_pow] at hn
    exact hn
end GlobalTheory.ZV.GraphSystem
