-- Prove2me | solution 1 for ModelDimension.Tan.mul_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:30:48.571201+00:00
-- url     : https://prove2.me/submissions/50c4a029-e77a-4418-b9a9-9ec2f0a82ecc

import Mathlib
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionField
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_b8.hex_ff.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsCorr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Tan
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (IsGrpPullback pushHom preHom)
variable {R : Type} [CommRing R]
variable {S₁ S₂ S₃ : Scheme.{0}} {G₁ : Over S₁} {G₂ : Over S₂} {G₃ : Over S₃} [GrpObj G₁] [GrpObj G₂] [GrpObj G₃]
  {O : Type} {a₁ : O → (G₁ ⟶ G₁)} {a₂ : O → (G₂ ⟶ G₂)} {a₃ : O → (G₃ ⟶ G₃)}
  {x₁ : Spec (CommRingCat.of R) ⟶ S₁} {x₂ : Spec (CommRingCat.of R) ⟶ S₂} {x₃ : Spec (CommRingCat.of R) ⟶ S₃}
variable {f : S₁ ⟶ S₂} {φ : G₁.left ⟶ G₂.left}
namespace ModelDimension.Tan
theorem _root_.solution (h : IsGrpPullback G₁ G₂ f φ) {Z : Scheme.{0}} {a : Z ⟶ S₁} {b : Z ⟶ S₂} (hab : a ≫ f = b)
    (x y : Over.mk a ⟶ G₁) (x₀ y₀ : Over.mk b ⟶ G₂) (hx : x₀.left = x.left ≫ φ) (hy : y₀.left = y.left ≫ φ) :
    (x₀ * y₀).left = (x * y).left ≫ φ := by
  subst hab
  exact h.2 (Over.mk a) x y x₀ y₀ hx hy
end ModelDimension.Tan
