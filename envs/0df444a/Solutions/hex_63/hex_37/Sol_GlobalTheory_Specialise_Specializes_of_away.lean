-- Prove2me | solution 1 for GlobalTheory.Specialise.Specializes.of_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:36:58.813703+00:00
-- url     : https://prove2.me/submissions/84e2a05f-edc6-4dda-8d3c-e272d9727d85

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes
import Theorems.hex_55.hex_a3.Thm_GlobalTheory_Specialise_awayRing_hom_ext
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
theorem _root_.solution (hi : Function.Injective i) (ev : R →+* C) {r : R} (hr : ev r ≠ 0)
    {ξ : Sp (awayRing i r) ⟶ X} (hξ : ξ ≫ p = spMap (toAway i r) ≫ b) :
    Specializes hi ev p b (spMap (awayRing i r).subtype ≫ ξ) (spMap (awayEv hi ev hr) ≫ ξ) := by
  have h0 := ne_zero_of_ev hi hr
  let g := awayLift hi h0 (algebraMap R (LocAt ev)) (LocAt.isUnit_algebraMap hr)
  have hg : ∀ a, g (toAway i r a) = algebraMap R _ a := awayLift_toAway _ _ _ _
  refine ⟨spMap g ≫ ξ, by rw [Category.assoc, hξ, spMap_spMap hg], spMap_spMap (DFunLike.congr_fun
    (awayRing_hom_ext hi h0 (g := (LocAt.emb hi ev).comp g) fun a => ?_)) ξ, spMap_spMap (DFunLike.congr_fun
    (awayRing_hom_ext hi h0 (g := (LocAt.eval ev).comp g) fun a => ?_)) ξ⟩
  · rw [RingHom.comp_apply, hg, LocAt.emb_algebraMap]; rfl
  · rw [RingHom.comp_apply, hg, LocAt.eval_algebraMap, awayEv_toAway]
end Specializes
end GlobalTheory.Specialise
