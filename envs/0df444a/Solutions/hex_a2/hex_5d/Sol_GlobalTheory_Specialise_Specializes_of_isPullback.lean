-- Prove2me | solution 1 for GlobalTheory.Specialise.Specializes.of_isPullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:20:42.124372+00:00
-- url     : https://prove2.me/submissions/fc4b6e47-5ee1-4fbd-b25c-057b54ff9e24

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes
import Theorems.hex_fd.hex_0a.Thm_GlobalTheory_Specialise_LocAt_hom_ext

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
theorem _root_.solution {X' S' : Scheme.{0}} {p' : X' ⟶ S'} {f : X ⟶ X'} {g : S ⟶ S'}
    (sq : IsPullback f p p' g) (hx : x ≫ p = spMap i ≫ b) (hy : y ≫ p = spMap ev ≫ b)
    (h : Specializes hi ev p' (b ≫ g) (x ≫ f) (y ≫ f)) : Specializes hi ev p b x y := by
  obtain ⟨ξ, hp, h₁, h₂⟩ := h
  refine ⟨sq.lift ξ (spMap (algebraMap R _) ≫ b) (by rw [hp, Category.assoc]), sq.lift_snd _ _ _,
    sq.hom_ext ?_ ?_, sq.hom_ext ?_ ?_⟩
  · rw [Category.assoc, sq.lift_fst, h₁]
  · rw [Category.assoc, sq.lift_snd, hx, spMap_spMap (LocAt.emb_algebraMap hi ev)]
  · rw [Category.assoc, sq.lift_fst, h₂]
  · rw [Category.assoc, sq.lift_snd, hy, spMap_spMap (LocAt.eval_algebraMap ev)]
end Specializes
end GlobalTheory.Specialise
