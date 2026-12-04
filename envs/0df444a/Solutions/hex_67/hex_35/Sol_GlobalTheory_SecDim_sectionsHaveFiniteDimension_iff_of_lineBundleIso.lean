-- Prove2me | solution 1 for GlobalTheory.SecDim.sectionsHaveFiniteDimension_iff_of_lineBundleIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:31:29.608635+00:00
-- url     : https://prove2.me/submissions/3ce99dbc-614a-460b-8036-8020c292f14a

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUniqueLbIsoPullEqOfCoheightLeOne
import Definitions.hex_45.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsHaveFiniteDimensionInvarianceIsomorphism
import Theorems.hex_2c.hex_f0.Thm_GlobalTheory_SecDim_lineBundle_global_sections_functionField_iff
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_9e.hex_65.Thm_GlobalTheory_ZV_MapDeg_finrank_eq
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_14.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_secOfIso_spec
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow


section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV
noncomputable section
namespace GlobalTheory.SecDim
variable {K : Type} [Field K] {X Y : Scheme.{0}}
private theorem sep_lemma' {U : X.Opens} {J : Type} (V : J → X.Opens) (hV : ∀ i, V i ≤ U) (hc : U ≤ ⨆ i, V i)
    (x y : Γ(X, U)) (h : ∀ i, DVR.rs (hV i) x = DVR.rs (hV i) y) : x = y :=
  X.sheaf.eq_of_locally_eq' V U (fun i => homOfLE (hV i)) hc x y h
private theorem rs_resG_global_eq_rs_resG_global {U U' V : X.Opens} (h1 : V ≤ U) (h2 : V ≤ U') (c : Γ(X, ⊤)) :
    DVR.rs h1 (resG X le_top c) = DVR.rs h2 (resG X le_top c) := by
  simp only [DVR.rs, resG]
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp, ← Functor.map_comp]
  rfl
private theorem exists_sections_map_of_lbIso (p : X ⟶ Sp K) {A B : LB X} (hA : A.IsLB) (hB : B.IsLB) (H : LBIso A B) :
    ∃ T : (letI := secModule p A; letI := secModule p B; B.Sec →ₗ[K] A.Sec), Function.Injective T := by
  let _ : Module K A.Sec := secModule p A
  let _ : Module K B.Sec := secModule p B
  obtain ⟨u, hu⟩ := H
  have sepA : ∀ a (x y : Γ(X, A.U a)),
      (∀ b, DVR.rs (inf_le_left : A.U a ⊓ B.U b ≤ A.U a) x = DVR.rs inf_le_left y) → x = y :=
    fun a x y h => sep_lemma' (fun b => A.U a ⊓ B.U b) (fun b => inf_le_left) (DVR.cover_inf hB a) x y h
  have sepB : ∀ b (x y : Γ(X, B.U b)),
      (∀ a, DVR.rs (inf_le_right : A.U a ⊓ B.U b ≤ B.U b) x = DVR.rs inf_le_right y) → x = y :=
    fun b x y h => sep_lemma' (fun a => A.U a ⊓ B.U b) (fun a => inf_le_right)
      (by simpa only [inf_comm] using DVR.cover_inf (A := B) (B := A) hA b) x y h
  refine ⟨{ toFun := fun t => DVR.secOfIso t hu hA hB, map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro t t'
    refine DVR.SecOps.sec_ext fun a => sepA a _ _ fun b => ?_
    show DVR.rs _ ((DVR.secOfIso (t + t') hu hA hB).f a) =
      DVR.rs _ ((DVR.secOfIso t hu hA hB).f a + (DVR.secOfIso t' hu hA hB).f a)
    have e1 := DVR.secOfIso_spec (t + t') hu hA hB a b
    have e2 := DVR.secOfIso_spec t hu hA hB a b
    have e3 := DVR.secOfIso_spec t' hu hA hB a b
    simp only [DVR.rs] at e1 e2 e3 ⊢
    rw [map_add, e1, e2, e3]
    simp only [DVR.isoCand, DVR.rs]
    rw [← mul_add, ← map_add]
    rfl
  · intro k t
    refine DVR.SecOps.sec_ext fun a => sepA a _ _ fun b => ?_
    show DVR.rs _ ((DVR.secOfIso (constHom p k • t) hu hA hB).f a) =
      DVR.rs _ (resG X le_top (constHom p k) * (DVR.secOfIso t hu hA hB).f a)
    have e1 := DVR.secOfIso_spec (constHom p k • t) hu hA hB a b
    have e2 := DVR.secOfIso_spec t hu hA hB a b
    have r1 := rs_resG_global_eq_rs_resG_global (inf_le_right : A.U a ⊓ B.U b ≤ B.U b) (inf_le_left : A.U a ⊓ B.U b ≤ A.U a)
      (constHom p k)
    have hsm : (constHom p k • t).f b = resG X le_top (constHom p k) * t.f b := rfl
    simp only [DVR.rs] at e1 e2 r1 ⊢
    rw [map_mul, e1, e2]
    simp only [DVR.isoCand, DVR.rs]
    rw [hsm, map_mul, r1]
    ring
  · intro t t' htt
    refine DVR.SecOps.sec_ext fun b => sepB b _ _ fun a => ?_
    have h3 : DVR.isoCand u t a b = DVR.isoCand u t' a b := by
      rw [← DVR.secOfIso_spec t hu hA hB a b, ← DVR.secOfIso_spec t' hu hA hB a b]
      exact congrArg (fun s => DVR.rs (inf_le_left : A.U a ⊓ B.U b ≤ A.U a) (s.f a)) htt
    simp only [DVR.isoCand] at h3
    exact (Units.mul_right_inj _).1 h3
private theorem finiteDimensional_of_lbIso_sections {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (g : W →ₗ[K] V) (hf : Function.Injective f) (hg : Function.Injective g) (r : ℕ) :
    Nonempty ((Fin r → K) ≃ₗ[K] V) → Nonempty ((Fin r → K) ≃ₗ[K] W) := by
  rintro ⟨e⟩
  have : FiniteDimensional K V := LinearEquiv.finiteDimensional e
  have : FiniteDimensional K W := Module.Finite.of_injective g hg
  have h1 := LinearMap.finrank_le_finrank_of_injective hf
  have h2 := LinearMap.finrank_le_finrank_of_injective hg
  have h3 : Module.finrank K V = r := by rw [← e.finrank_eq]; simp
  exact ⟨LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun]; omega)⟩
end GlobalTheory.SecDim
end
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV
noncomputable section
open GlobalTheory GlobalTheory.SecDim
variable {K : Type} [Field K] {X Y : Scheme.{0}}
namespace GlobalTheory.SecDim
theorem _root_.solution (p : X ⟶ Sp K) {M M' : LB X} (hM : M.IsLB) (hM' : M'.IsLB) (h : LBIso M M') (r : ℕ) :
    SectionsHaveFiniteDimension p M r ↔ SectionsHaveFiniteDimension p M' r := by
  obtain ⟨T, hT⟩ := exists_sections_map_of_lbIso p hM hM' h
  obtain ⟨T', hT'⟩ := exists_sections_map_of_lbIso p hM' hM (LBIso.symm h)
  rw [lineBundle_global_sections_functionField_iff, lineBundle_global_sections_functionField_iff]
  let _ : Module K M.Sec := secModule p M
  let _ : Module K M'.Sec := secModule p M'
  exact ⟨finiteDimensional_of_lbIso_sections T' T hT' hT r, finiteDimensional_of_lbIso_sections T T' hT hT' r⟩
end GlobalTheory.SecDim
