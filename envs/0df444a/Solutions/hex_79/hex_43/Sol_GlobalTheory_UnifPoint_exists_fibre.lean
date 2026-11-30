-- Prove2me | solution 1 for GlobalTheory.UnifPoint.exists_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:56:26.834131+00:00
-- url     : https://prove2.me/submissions/b18787f9-c71c-4d83-af5e-63fd13dc1abc

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_24.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_T2SpacePtsOverOfIsSeparated
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_48.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearEquivOfPeriod
import Theorems.hex_7a.hex_5e.Thm_GlobalTheory_UnifPoint_exists_linearEquiv_of_period
import Theorems.hex_15.hex_95.Thm_GlobalTheory_UnifPoint_exists_pointEquiv
import Theorems.hex_87.hex_ba.Thm_GlobalTheory_UnifPoint_weilIs_congr
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_4e.hex_a7.Thm_GlobalTheory_countable_of_isDiscrete_finiteDimensional
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.UnifPoint
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {S : Scheme.{0}} {g : ℕ}
namespace GlobalTheory.UnifPoint
theorem _root_.solution (hW : WeilPull) {t : SAB H S} {y : Sp ℂ ⟶ S} {t₁ : SAB H (Sp ℂ)} (m : SABMap t₁ t y)
    {D : Datum H} {ty : Fin g → (E →+* ℂ)} {P : D.La →+ (Fin g → ℂ)} (hP : IsPeriod D ty P)
    {e : (Fin g → ℂ) → (Over.mk y ⟶ t.G)} (he : IsExp e) (hr : ReadsPeriods t unitOn D ty P e) :
    ∃ e₁ : (Fin g → ℂ) → (𝟙_ (Over (Sp ℂ)) ⟶ t₁.G), (∀ z, (e₁ z).left ≫ m.φ = (e z).left) ∧
      (∀ z w, e₁ (z + w) = e₁ z * e₁ w) ∧ Function.Surjective e₁ ∧ ReadsPeriods t₁ unitOn D ty P e₁ ∧
      ∀ (g₀ : ℕ) (u : HolUnif t₁.G t₁.PP.L g₀), ∃ h : (Fin g₀ → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), ∀ z, e₁ (h z) = u.ex z := by
  obtain ⟨β, hβ⟩ := exists_pointEquiv m.cart
  have h₁ : ∀ z, (β.symm (e z)).left ≫ m.φ = (e z).left := fun z => by rw [← hβ, β.apply_symm_apply]
  refine ⟨fun z => β.symm (e z), h₁, fun z w => by simp only [he.1, map_mul], β.symm.surjective.comp he.2.1,
    ⟨fun z => by rw [← hr.1, β.symm.map_eq_one_iff], fun a z => ?_, fun k a b c hk hc => ?_⟩, fun g₀ u => ?_⟩
  · apply β.injective
    rw [β.apply_symm_apply, hr.2.1]
    apply Over.OverMorphism.ext
    rw [hβ, Over.comp_left, Over.comp_left, Category.assoc, m.act, ← Category.assoc, h₁]
  · obtain ⟨w, hw, -⟩ := m.lin
    refine (hW _ _ t.G t₁.G y m.φ _ _ t.PP.isLB t₁.PP.isLB m.cart ⟨w, hw⟩ _ k _ _ (pushPt m.cart.1.w _)
      (pushPt m.cart.1.w _) _ rfl rfl).2 ?_
    exact weilIs_congr (Category.id_comp y).symm (h₁ _).symm (h₁ _).symm (hr.2.2 k a b c hk hc)
  · have := u.discrete
    obtain ⟨h, hh⟩ := exists_linearEquiv_of_period hP he hr.1 (e₀ := fun z => β (u.ex z))
      (fun z w => by rw [u.ex_add, map_mul]) (β.surjective.comp u.ex_onto) (fun U f => by
        have k := u.hol (m.φ ⁻¹ᵁ U) ((m.φ.app U).hom f)
        simp only [hβ, Set.mem_univ, true_and, Points.valAt'_eq_valR] at k ⊢
        have k₂ : ∀ z, valR ((u.ex z).left ≫ m.φ) U f = valR (u.ex z).left (m.φ ⁻¹ᵁ U) ((m.φ.app U).hom f) :=
          fun z => Points.valR_comp (C := ℂ) (u.ex z).left m.φ U f
        exact ⟨k.1, k.2.congr fun z _ => k₂ z⟩)
      ((countable_of_isDiscrete_finiteDimensional (s := (u.Λ : Set (Fin g₀ → ℂ)))
        DiscreteTopology.isDiscrete).mono fun z hz => (u.ker z).1 (β.map_eq_one_iff.1 hz))
    exact ⟨h, fun z => by simp only [hh, β.symm_apply_apply]⟩
end GlobalTheory.UnifPoint
