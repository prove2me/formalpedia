-- Prove2me | solution 1 for GlobalTheory.Specialise.Specializes.change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:18:26.298053+00:00
-- url     : https://prove2.me/submissions/dc38028f-06ea-44b1-8741-b274f247bca7

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes
import Theorems.hex_fd.hex_0a.Thm_GlobalTheory_Specialise_LocAt_hom_ext
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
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
theorem _root_.solution (h : Specializes hi ev p b x y) {R' K' C' : Type} [CommRing R'] [Field K'] [Field C']
    {i' : R' →+* K'} (hi' : Function.Injective i') (ev' : R' →+* C') (ρ : R →+* R') (κ : K →+* K') (γ : C →+* C')
    (hκ : ∀ a, i' (ρ a) = κ (i a)) (hγ : ∀ a, ev' (ρ a) = γ (ev a)) :
    Specializes hi' ev' p (spMap ρ ≫ b) (spMap κ ≫ x) (spMap γ ≫ y) := by
  obtain ⟨ξ, hp, rfl, rfl⟩ := h
  let g : LocAt ev →+* LocAt ev' := IsLocalization.lift (M := (RingHom.ker ev).primeCompl)
    (g := (algebraMap R' _).comp ρ) fun s => LocAt.isUnit_algebraMap (s := ρ s) (by
      rw [hγ]; exact (map_ne_zero γ).2 s.2)
  have hg : ∀ a, g (algebraMap R _ a) = algebraMap R' _ (ρ a) := IsLocalization.lift_eq _
  refine ⟨spMap g ≫ ξ, ?_, ?_, ?_⟩
  · rw [Category.assoc, hp, spMap_spMap (g'' := (algebraMap R' _).comp ρ) hg,
      spMap_spMap (g'' := (algebraMap R' _).comp ρ) fun _ => rfl]
  · rw [spMap_spMap (g'' := κ.comp (LocAt.emb hi ev)) (g' := κ) fun _ => rfl]
    refine spMap_spMap (DFunLike.congr_fun (LocAt.hom_ext (g := (LocAt.emb hi' ev').comp g) fun a => ?_)) ξ
    simp only [RingHom.comp_apply, hg, LocAt.emb_algebraMap, hκ]
  · rw [spMap_spMap (g'' := γ.comp (LocAt.eval ev)) (g' := γ) fun _ => rfl]
    refine spMap_spMap (DFunLike.congr_fun (LocAt.hom_ext (g := (LocAt.eval ev').comp g) fun a => ?_)) ξ
    simp only [RingHom.comp_apply, hg, LocAt.eval_algebraMap, hγ]
end Specializes
end GlobalTheory.Specialise
