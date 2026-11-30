-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HtLatModel.ga_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:30:16.564275+00:00
-- url     : https://prove2.me/submissions/8b67de24-a773-4d08-b4ac-d6588b60fb0d

import Mathlib
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
import Definitions.hex_10.hex_1d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GaIsHTFormOver

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HtLatModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {G : Over X} [GrpObj G] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.HtLatModel
theorem _root_.solution {R : Type} [CommRing R] (x : Spec (CommRingCat.of R) ⟶ X) (N : ℕ) (hN : IsUnit (N : R))
    (Y : Over (Spec (CommRingCat.of R))) (g : Over.mk (Y.hom ≫ x) ⟶ LieInh.gaObj X) (hg : g ^ N = 1) : g = 1 := by
  let φ : (Over.mk (Y.hom ≫ x) ⟶ LieInh.gaObj X) →* Multiplicative Γ(Y.left, ⊤) :=
    ⟨⟨LieInh.gaEquiv _, LieInh.gaEquiv_one⟩, LieInh.gaEquiv_mul⟩
  apply (LieInh.gaEquiv _).injective
  change φ g = φ 1
  have h1 : φ g ^ N = 1 := by rw [← map_pow, hg, map_one]
  have h2 : (N : Γ(Y.left, ⊤)) * (φ g).toAdd = 0 := by
    have := congrArg Multiplicative.toAdd h1
    simpa [nsmul_eq_mul] using this
  have h3 : IsUnit (N : Γ(Y.left, ⊤)) := by
    have := hN.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ Y.hom.appTop).hom
    simpa using this
  rw [map_one]
  exact h3.mul_right_eq_zero.1 h2
end GlobalTheory.CompanionTheory.Ar.HtLatModel
