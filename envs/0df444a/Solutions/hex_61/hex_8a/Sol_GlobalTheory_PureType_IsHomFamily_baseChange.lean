-- Prove2me | solution 1 for GlobalTheory.PureType.IsHomFamily.baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:43:22.689486+00:00
-- url     : https://prove2.me/submissions/a11acb08-7aa8-431c-a7e2-e5ea2d4942b7

import Mathlib
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
import Definitions.hex_3d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsLieCombOneIffComp
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_7d.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsHomFamilyBaseChange
import Theorems.hex_53.hex_ba.Thm_GlobalTheory_PureType_eq_of_comp_eq
import Theorems.hex_42.hex_c4.Thm_GlobalTheory_PureType_isMonHom_over
import Theorems.hex_ac.hex_0c.Thm_GlobalTheory_PureType_mul_over
import Theorems.hex_3d.hex_25.Thm_GlobalTheory_PureType_lbIso_pow_over
import Theorems.hex_a9.hex_16.Thm_GlobalTheory_PureType_spMap_spMap
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_47.hex_d0.Thm_GlobalTheory_LieMultiple_isLieComb_one_iff
import Theorems.hex_7b.hex_a4.Thm_GlobalTheory_LieMultiple_isLieComb_one_iff_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory
open GlobalTheory.PureType
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.PureType
namespace IsHomFamily
theorem _root_.solution {D : Datum H} {R R' : Type} [CommRing R] [CommRing R'] {f : R →+* R'}
    {t : SAB H (Sp R)} {t' : SAB H (Sp R')} (m : SABMap t' t (spMap f))
    {B : Over (Sp R)} {B' : Over (Sp R')} [GrpObj B] [GrpObj B'] {β : B'.left ⟶ B.left}
    (hβ : IsGrpPullback B' B (spMap f) β) {M : LB B.left} {M' : LB B'.left} (hM : M.IsLB) (hM' : M'.IsLB)
    (eM : LBIso M' (M.pull β)) {v : epsR R ⟶ B} {v' : epsR R' ⟶ B'}
    (hv : v'.left ≫ β = spMap (Chart.dualMapR f) ≫ v.left) {L : Submodule (𝓞 E) D.La} {ρ : R} {S : Set L}
    {φ : L → (B ⟶ t.G)} {φ' : L → (B' ⟶ t'.G)} (hφ : ∀ a, (φ' a).left ≫ m.φ = β ≫ (φ a).left)
    (h : IsHomFamily t B M v L ρ S φ) : IsHomFamily t' B' M' v' L (f ρ) S φ' := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  have hact : ∀ s a, (φ' a ≫ t'.act.act s).left ≫ m.φ = β ≫ (φ a ≫ t.act.act s).left := fun s a => by
    rw [Over.comp_left, Over.comp_left, Category.assoc, m.act, ← Category.assoc, hφ, Category.assoc]
  refine ⟨fun a => have := h₁ a; isMonHom_over hβ m.cart (hφ a), fun a b => eq_of_comp_eq m.cart.1 ?_,
    fun s a => eq_of_comp_eq m.cart.1 ?_, fun a => ?_, fun a ha => ?_⟩
  · rw [mul_over hβ.1.w m.cart (hφ a) (hφ b), ← h₂]
    exact hφ _
  · rw [hact, ← h₃]
    exact hφ _
  · have e := (LieMultiple.isLieComb_one_iff _ _ _).1 (h₄ a)
    rw [LieMultiple.isLieComb_one_iff_comp]
    refine eq_of_comp_eq m.cart.1 ?_
    show (v'.left ≫ (φ' a ≫ t'.act.act H.rt).left) ≫ m.φ = (spMap (epsScaleR (f ρ)) ≫ v'.left ≫ (φ' a).left) ≫ m.φ
    rw [Category.assoc, hact, Category.assoc, Category.assoc, hφ, ← Category.assoc, ← Category.assoc v'.left, hv,
      Category.assoc, ← Over.comp_left, e, Over.comp_left, Category.assoc, ← Category.assoc, ← Category.assoc (spMap _) (spMap _),
      spMap_spMap, spMap_spMap]
    congr 2
    ext a <;> simp [Chart.dualMapR, epsScaleR, TrivSqZeroExt.algebraMap_eq_inl]
  · obtain ⟨N, hN, hI⟩ := h₅ a ha
    obtain ⟨w, g, -⟩ := m.lin
    exact ⟨N, hN, lbIso_pow_over (hφ a) t.PP.isLB t'.PP.isLB hM hM' ⟨w, g⟩ eM hI⟩
end IsHomFamily
end GlobalTheory.PureType
