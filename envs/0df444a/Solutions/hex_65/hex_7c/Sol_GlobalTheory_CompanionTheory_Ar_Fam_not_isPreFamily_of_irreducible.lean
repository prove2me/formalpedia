-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fam.not_isPreFamily_of_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:58:55.973131+00:00
-- url     : https://prove2.me/submissions/cfd37388-2238-47f2-8a0c-0385aeb86858

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar.Num
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg)
noncomputable section
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
variable {F : Type} [Field F] [Fintype F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ}
variable {X : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X} {V : Type} [AddCommGroup V] [Module Ω V]
open GlobalTheory.CompanionTheory.Ar.Fam
omit [∀ k, Fintype (J k)]
namespace GlobalTheory.CompanionTheory.Ar.Fam
theorem _root_.solution (x : (Σ k, J k) → Ω) {p : ℕ} (hp : 3 ≤ p) (hi : Irreducible (p : O)) (w : O)
    (σ : Sg → F →+* IsLocalRing.ResidueField O) (φ : Equiv.Perm Sg) (D : (∀ k, J k) → LieLatticeData Ω F n Sg r s) :
    ¬ IsPreFamily O x p w σ φ D := by
  intro h
  obtain ⟨u, hu, e⟩ := h.char.2.1
  exact not_irreducible_pow (x := w) (n := p - 1) (by omega) (e ▸ (irreducible_isUnit_mul hu).2 hi)
end GlobalTheory.CompanionTheory.Ar.Fam
