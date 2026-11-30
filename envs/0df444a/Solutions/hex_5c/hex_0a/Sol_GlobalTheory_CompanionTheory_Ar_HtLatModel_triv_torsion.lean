-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HtLatModel.triv_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:25:33.912258+00:00
-- url     : https://prove2.me/submissions/ed805118-8eaf-439e-a1a6-7056601b2da9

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
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] (x : Spec (CommRingCat.of R) ⟶ X) (N : ℕ)
    (h : ∀ (Y : Over (Spec (CommRingCat.of R))) (g : Over.mk (Y.hom ≫ x) ⟶ G), g ^ N = 1 → g = 1) :
    (triv R).IsTorsionAlong G x N (1 : Over.mk x ⟶ G).left := by
  have key : ∀ (Y : Over (Spec (CommRingCat.of R))) (y : Y ⟶ (triv R).G),
      y.left ≫ (1 : Over.mk x ⟶ G).left = (1 : Over.mk (Y.hom ≫ x) ⟶ G).left := by
    intro Y y
    have hy : y.left = Y.hom := (Category.comp_id _).symm.trans (Over.w y)
    have := MonObj.comp_one (M := G) (Over.homMk Y.hom rfl : Over.mk (Y.hom ≫ x) ⟶ Over.mk x)
    rw [hy]
    exact congrArg (fun q => q.left) this
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Over.w (1 : Over.mk x ⟶ G)).trans (Category.id_comp _).symm
  · intro Y y z y₀ z₀ hy hz
    rw [key] at hy hz ⊢
    rw [Over.OverMorphism.ext hy, Over.OverMorphism.ext hz, _root_.mul_one]
  · intro Y y z _
    exact toUnit_unique _ _
  · intro Y g
    constructor
    · intro hg
      exact ⟨toUnit _, by rw [key, h Y g hg]⟩
    · rintro ⟨y, hy⟩
      rw [key] at hy
      rw [← Over.OverMorphism.ext hy, one_pow]
end GlobalTheory.CompanionTheory.Ar.HtLatModel
