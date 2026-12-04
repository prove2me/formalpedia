-- Prove2me | solution 1 for GlobalTheory.TorsionUnram.exists_subalgebra_of_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:36:58.821036+00:00
-- url     : https://prove2.me/submissions/3babca99-8a98-4cfb-97e3-ea2c01ca3685

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_56.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsDiscreteValuationRingOfMaximalIdealEqSpa
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_27.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ValuationRingOfFlatOfFormallyUnramified
import Definitions.hex_3e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsUnitNatCastSections
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_d3.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsAbelianVarietyStatement
import Definitions.hex_9b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnramifiedExtTorsionPointsGoodReduction
import Theorems.hex_ed.hex_ca.Thm_P2M_GlobalTheory_TorsionUnram_spMap_comp__2ee7210ab041
import Theorems.hex_9b.hex_dd.Thm_GlobalTheory_TorsionUnram_exists_lift_finset
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1c.hex_36.Thm_GlobalTheory_eq_of_preconnected_of_unramified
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
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorsionUnram
namespace GlobalTheory.TorsionUnram
theorem _root_.solution {T Ω F : Type} [CommRing T] [IsDomain T]
    [IsDiscreteValuationRing T] [Field Ω] [Field F] [IsAlgClosed F] [Algebra T F]
    (X : Over (Sp T)) [Etale X.hom] [IsSeparated X.hom] (ρ : T →+* Ω) (hρ : IsLocalHom ρ)
    (hj : Function.Injective (algebraMap T F)) [Finite (Over.mk (spMap ρ) ⟶ X)]
    [Finite (Over.mk (spMap (algebraMap T F)) ⟶ X)]
    (hc : Nat.card (Over.mk (spMap (algebraMap T F)) ⟶ X) ≤ Nat.card (Over.mk (spMap ρ) ⟶ X)) :
    ∃ (T' : Subalgebra T F) (_ : IsDiscreteValuationRing T'),
      (∀ π : T, Irreducible π → Irreducible (algebraMap T T' π)) ∧
      ∀ x : Over.mk (spMap (algebraMap T F)) ⟶ X,
        ∃ x' : Sp T' ⟶ X.left, spMap (T'.val.toRingHom) ≫ x' = x.left := by
  have := Fintype.ofFinite (Over.mk (spMap ρ) ⟶ X)
  obtain ⟨T₁, _, _, _, σ, ρ', j', h1, h2, h3, h4, h5, h6⟩ :=
    exists_lift_finset X.hom ρ hρ _ hj (𝟙 _) (fun i : Over.mk (spMap ρ) ⟶ X => i.left)
      (fun i => (Over.w i).trans (Category.comp_id _).symm) Finset.univ
  choose l hl hl' using fun i => h6 i (Finset.mem_univ i)
  let Φ : (Over.mk (spMap ρ) ⟶ X) → (Over.mk (spMap (algebraMap T F)) ⟶ X) := fun i =>
    Over.homMk (spMap j' ≫ l i) (by
      show (spMap j' ≫ l i) ≫ X.hom = spMap (algebraMap T F)
      rw [Category.assoc, hl', Category.comp_id, ← spMap_comp', h4])
  have hΦ : Function.Injective Φ := fun a b hab => by
    have e : l a = l b := eq_of_preconnected_of_unramified X.hom ((hl' a).trans (hl' b).symm)
      (spMap j') congr(($hab).left)
    exact Over.OverMorphism.ext ((hl a).symm.trans (e ▸ hl b))
  have hΦ' := (hΦ.bijective_of_nat_card_le hc).2
  letI := σ.toAlgebra
  let j₁ : T₁ →ₐ[T] F := ⟨j', fun t => congr($h4 t)⟩
  let e : T₁ ≃ₐ[T] j₁.range := AlgEquiv.ofInjective j₁ h3
  refine ⟨j₁.range, IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e,
    fun π hπ => ?_, fun x => ?_⟩
  · rw [← e.commutes]
    exact (h5 π hπ).map e
  · obtain ⟨i, rfl⟩ := hΦ' x
    refine ⟨spMap e.toRingEquiv.toRingHom ≫ l i, ?_⟩
    rw [← Category.assoc, ← spMap_comp']
    rfl
end GlobalTheory.TorsionUnram
