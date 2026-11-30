-- Prove2me | solution 1 for GlobalTheory.Specialise.Specializes.map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T10:18:24.901057+00:00
-- url     : https://prove2.me/submissions/66644078-ef82-4984-8070-a20ee2912070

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
namespace Specializes
theorem _root_.solution (h : Specializes hi ev p b x y) {X' S' : Scheme.{0}} {p' : X' ⟶ S'} (f : X ⟶ X')
    (g : S ⟶ S') (w : f ≫ p' = p ≫ g) : Specializes hi ev p' (b ≫ g) (x ≫ f) (y ≫ f) := by
  obtain ⟨ξ, hp, rfl, rfl⟩ := h
  exact ⟨ξ ≫ f, by rw [Category.assoc, w, ← Category.assoc, hp, Category.assoc], by rw [Category.assoc],
    by rw [Category.assoc]⟩
end Specializes
end GlobalTheory.Specialise
