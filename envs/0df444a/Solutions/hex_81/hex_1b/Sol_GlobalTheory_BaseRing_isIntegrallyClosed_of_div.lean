-- Prove2me | solution 1 for GlobalTheory.BaseRing.isIntegrallyClosed_of_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:53:29.014368+00:00
-- url     : https://prove2.me/submissions/069f299d-c703-4f81-bfe2-1c805262c6c0

import Mathlib
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_7a.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelCoefficientInclusionsEtaleOpenImmersion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
noncomputable section
open GlobalTheory GlobalTheory.BaseRing
namespace GlobalTheory.BaseRing
theorem _root_.solution (R : Subring ℂ)
    (h : ∀ x y : R, (y : ℂ) ≠ 0 → IsIntegral R ((x : ℂ) / y) → (x : ℂ) / y ∈ R) : IsIntegrallyClosed R := by
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro z hz
  have hinj : Function.Injective (Algebra.ofId R ℂ) := Subtype.val_injective
  let φ : FractionRing R →ₐ[R] ℂ := IsFractionRing.liftAlgHom hinj
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := R) z
  have hy0 : (y : ℂ) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hy (Subtype.ext h0)
  have e : φ (algebraMap R _ x / algebraMap R _ y) = (x : ℂ) / y := by
    rw [map_div₀, φ.commutes, φ.commutes]; rfl
  have := h x y hy0 (e ▸ hz.map φ)
  refine ⟨⟨_, this⟩, φ.toRingHom.injective ?_⟩
  change φ _ = φ _
  rw [e, φ.commutes]; rfl
end GlobalTheory.BaseRing
