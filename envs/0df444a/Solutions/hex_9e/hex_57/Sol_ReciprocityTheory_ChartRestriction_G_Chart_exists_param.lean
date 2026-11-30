-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Chart.exists_param
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:37:13.44098+00:00
-- url     : https://prove2.me/submissions/a1953920-af0d-45f9-a56a-3d392653f847

import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
import Theorems.hex_d9.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_etale_parameter_exists
import Theorems.hex_23.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_lift_aux
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Chart
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
namespace ReciprocityTheory.ChartRestriction.G.Chart
theorem _root_.solution {B : Type} [CommRing B] [Algebra R B] [Algebra.Smooth R B] (e : B →ₐ[R] R) (p : Ideal R) [p.IsPrime] :
    ∃ f : B, e f ∉ p ∧ ∃ (n : ℕ) (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra (Localization.Away (e f)) S)
      (_ : IsScalarTower R (Localization.Away (e f)) S) (_ : Algebra (MvPolynomial (Fin n) (Localization.Away (e f))) S)
      (_ : IsScalarTower (Localization.Away (e f)) (MvPolynomial (Fin n) (Localization.Away (e f))) S)
      (_ : Algebra.FormallyEtale (MvPolynomial (Fin n) (Localization.Away (e f))) S) (toS : B →ₐ[R] S),
      (∀ {A : Type} [CommRing A] [Algebra R A] (φ₁ φ₂ : S →ₐ[R] A), φ₁.comp toS = φ₂.comp toS → φ₁ = φ₂) ∧
      ∀ {A : Type} [CommRing A] [Algebra R A] [Algebra (Localization.Away (e f)) A] [IsScalarTower R (Localization.Away (e f)) A]
        (φ : B →ₐ[R] A), IsUnit (φ f) → ∃ ψ : S →ₐ[Localization.Away (e f)] A, (ψ.restrictScalars R).comp toS = φ := by
  obtain ⟨f, hfq, n, _, hST, hSE⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := R) (p := p.comap e)
  have h₀ : Algebra.FormallyEtale (MvPolynomial (Fin n) R) (Localization.Away f) := inferInstance
  let S := Localization.Away (algebraMap R (Localization.Away f) (e f))
  have : Algebra.FormallyEtale (Localization.Away f) S := Algebra.FormallyEtale.of_isLocalization
    (Submonoid.powers (algebraMap R (Localization.Away f) (e f)))
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) R) S := Algebra.FormallyEtale.comp _ (Localization.Away f) S
  obtain ⟨iA, h1, iB, h2, h3⟩ := etale_parameter_exists (R' := Localization.Away (e f)) (S := S) (n := n) (e f) (by
    rw [IsScalarTower.algebraMap_apply R (Localization.Away f) S]; exact IsLocalization.Away.algebraMap_isUnit _)
  refine ⟨f, hfq, n, S, inferInstance, inferInstance, iA, h1, iB, h2, h3, _,
    fun {A} _ _ => (lift_aux (S₁ := Localization.Away f) f (e f)).1, fun {A} _ _ _ _ φ hu => ?_⟩
  obtain ⟨ψ, hψ⟩ := (lift_aux (S₁ := Localization.Away f) (S := S) f (e f)).2 φ hu (by
    rw [IsScalarTower.algebraMap_apply R (Localization.Away (e f)) A]; exact (IsLocalization.Away.algebraMap_isUnit _).map _)
  exact ⟨upS (s := e f) ψ, hψ⟩
end ReciprocityTheory.ChartRestriction.G.Chart
