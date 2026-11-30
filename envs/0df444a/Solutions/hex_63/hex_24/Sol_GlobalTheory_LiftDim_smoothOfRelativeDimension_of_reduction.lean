-- Prove2me | solution 1 for GlobalTheory.LiftDim.smoothOfRelativeDimension_of_reduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:38:25.262204+00:00
-- url     : https://prove2.me/submissions/deeb988b-5513-46c5-a1ee-e6f6068fdc88

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_31.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionOfNilpotentReduction
import Theorems.hex_74.hex_f6.Thm_GlobalTheory_LiftDim_surjective_spMap_of_nilpotent
import Theorems.hex_27.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_H1_dim_base
import Theorems.hex_bb.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.Published GlobalTheory.Published.GrothendieckMessing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LiftDim
namespace GlobalTheory.LiftDim
theorem _root_.solution : ∀ (R R₀ : Type) [CommRing R] [CommRing R₀] (π : R →+* R₀), Function.Surjective π → IsNilpotent (RingHom.ker π) →
    ∀ (g : ℕ) (X : Over (Sp R)) (X₀ : Over (Sp R₀)) (i : X₀.left ⟶ X.left), IsPullback i X₀.hom X.hom (spMap π) → Smooth X.hom →
    SmoothOfRelativeDimension g X₀.hom → SmoothOfRelativeDimension g X.hom := by
  intro R R₀ _ _ π hπ hnil g X X₀ i hpb hsm hg
  have hs : Surjective (spMap π) := surjective_spMap_of_nilpotent π hπ hnil
  have hi : Surjective i := MorphismProperty.of_isPullback hpb.flip hs
  have key : ∀ x : X.left, ∃ W : X.left.Opens, x ∈ W ∧ SmoothOfRelativeDimension g (W.ι ≫ X.hom) := by
    intro x
    obtain ⟨n, W, hx, hW⟩ := ReciprocityTheory.ChartRestriction.G.H1.exists_dim X.hom x
    obtain ⟨x₀, hx₀⟩ := hi.surj x
    have hn : n = g := ReciprocityTheory.ChartRestriction.G.H1.dim_base hpb hW hg x₀ (by rw [hx₀]; exact hx)
    subst hn
    exact ⟨W, hx, hW⟩
  choose W hW hd using key
  haveI : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} g) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension g) W ?_ hd
  exact top_unique fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x, hW x⟩
end GlobalTheory.LiftDim
