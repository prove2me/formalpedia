-- Prove2me | solution 1 for GlobalTheory.Specialise.le_preimage_of_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:35:03.338346+00:00
-- url     : https://prove2.me/submissions/847674d0-66d0-435e-991e-042253a21526

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Specialise
open GlobalTheory.Points GlobalTheory.AmpleSpan
variable {R K C : Type} [CommRing R] [Field K] [Field C] {i : R →+* K} {X S : Scheme.{0}}
variable {hi : Function.Injective i} {ev : R →+* C} {p : X ⟶ S} {b : Sp R ⟶ S} {x : Sp K ⟶ X} {y : Sp C ⟶ X}
namespace GlobalTheory.Specialise
theorem _root_.solution {ξ : Sp (LocAt ev) ⟶ X} {U : X.Opens} (h : ⊤ ≤ (spMap (LocAt.eval ev) ≫ ξ) ⁻¹ᵁ U) :
    ⊤ ≤ ξ ⁻¹ᵁ U := by
  have : IsLocalHom (CommRingCat.ofHom (LocAt.eval ev)).hom := LocAt.isLocalHom_eval ev
  rw [le_preimage_iff, ← Spec_closedPoint (f := CommRingCat.ofHom (LocAt.eval ev))]
  exact h (x := IsLocalRing.closedPoint C) trivial
end GlobalTheory.Specialise
