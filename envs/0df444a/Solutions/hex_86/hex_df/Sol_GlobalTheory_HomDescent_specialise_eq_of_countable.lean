-- Prove2me | solution 1 for GlobalTheory.HomDescent.specialise_eq_of_countable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:14:17.318382+00:00
-- url     : https://prove2.me/submissions/0dd7abfb-c71b-425a-a4f0-461f34a89a20

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_0f.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SpecialisationNumberFieldAndCountableValues
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Theorems.hex_b8.hex_b6.Thm_GlobalTheory_HomDescent_basis_repr_map
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_be.hex_bf.Thm_GlobalTheory_specialisation_numberField_and_countable_values
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.HomDescent
namespace GlobalTheory.HomDescent
theorem _root_.solution (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (R : Subalgebra k ℂ)
    (hR : R.FG) {B : Type} [CommRing B] [Algebra k B] {Z : Scheme.{0}} (Φ : Sp (R ⊗[k] B) ⟶ Z) (U : Z.Opens)
    (hU : IsAffineOpen U) (hΦ : ∀ x, Φ x ∈ U)
    (hc : (Set.range fun ρ : R →ₐ[k] ℂ =>
      spMap (Algebra.TensorProduct.map ρ (AlgHom.id k B)).toRingHom ≫ Φ).Countable)
    (ρ₁ : R →ₐ[k] ℂ) (hρ₁ : ∀ c : R, IsAlgebraic k c → ρ₁ c = c) :
    spMap (Algebra.TensorProduct.map ρ₁ (AlgHom.id k B)).toRingHom ≫ Φ =
      spMap (Algebra.TensorProduct.map R.val (AlgHom.id k B)).toRingHom ≫ Φ := by
  let Φ' := IsOpenImmersion.lift hU.fromSpec Φ (by
    rw [hU.range_fromSpec]; rintro _ ⟨x, rfl⟩; exact hΦ x)
  have hΦ' : Φ' ≫ hU.fromSpec = Φ := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨φ, hφ⟩ := Spec.map_surjective Φ'
  let G : (Γ(Z, U) ⟶ CommRingCat.of (ℂ ⊗[k] B)) → (Sp (ℂ ⊗[k] B) ⟶ Z) := fun a => Spec.map a ≫ hU.fromSpec
  have hG : Function.Injective G := fun a a' h => Spec.map_injective ((cancel_mono _).1 h)
  have e : ∀ ρ : R →ₐ[k] ℂ, spMap (Algebra.TensorProduct.map ρ (AlgHom.id k B)).toRingHom ≫ Φ =
      G (φ ≫ CommRingCat.ofHom (Algebra.TensorProduct.map ρ (AlgHom.id k B)).toRingHom) := fun ρ => by
    rw [← hΦ', ← hφ]
    simp only [G, Spec.map_comp, Category.assoc]
  rw [e, e]
  congr 1
  let b := Module.Basis.ofVectorSpace k B
  ext y
  apply (Algebra.TensorProduct.basis ℂ b).repr.injective
  ext i
  change (Algebra.TensorProduct.basis ℂ b).repr (Algebra.TensorProduct.map ρ₁ (AlgHom.id k B) (φ.hom y)) i =
    (Algebra.TensorProduct.basis ℂ b).repr (Algebra.TensorProduct.map R.val (AlgHom.id k B) (φ.hom y)) i
  rw [basis_repr_map, basis_repr_map]
  apply hρ₁
  refine (specialisation_numberField_and_countable_values k R hR _ 1 one_ne_zero).2 _
    ((hc.preimage_of_injOn hG.injOn).image fun a => (Algebra.TensorProduct.basis ℂ b).repr (a.hom y) i)
    fun ρ => ⟨_, ⟨ρ, e ρ⟩, ?_⟩
  exact basis_repr_map b ρ _ i
end GlobalTheory.HomDescent
