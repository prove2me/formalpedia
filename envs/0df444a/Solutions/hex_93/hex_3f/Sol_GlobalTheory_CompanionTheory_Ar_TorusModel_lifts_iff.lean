-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TorusModel.lifts_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:21:11.353548+00:00
-- url     : https://prove2.me/submissions/61ad6813-45dd-4276-862f-da8828cbc0f3

import Mathlib
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TorusModel
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X]
namespace GlobalTheory.CompanionTheory.Ar.TorusModel
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] (x : Sp R ⟶ S) (c : R →+* R') (δ : X →+ R)
    (δ' : X →+ R') :
    (lieModel x).Lifts c (𝟙 (splitTorus S X).left) δ (tanPt (spMap c ≫ x) δ') ↔ ∀ χ, δ' χ = c (δ χ) := by
  unfold LieModel.Lifts
  rw [Category.comp_id]
  constructor
  · intro h χ
    have := congrArg TrivSqZeroExt.snd (charVal_comp (dualMap c) (tanPt x δ) _ h χ)
    simpa [charVal_tanPt, dualMap] using this
  · intro h
    refine left_eq_of_charVal (dualMap c) ?_ (tanPt x δ) _ fun χ => ?_
    · rw [spMap_comp_eps x _ ((algebraMap R' (DualNumber R')).comp c)
        (by ext <;> simp [dualMap, TrivSqZeroExt.algebraMap_eq_inl]), ← Category.assoc, ← Spec.map_comp]
      rfl
    · rw [charVal_tanPt, charVal_tanPt]
      ext <;> simp [dualMap, h]
end GlobalTheory.CompanionTheory.Ar.TorusModel
