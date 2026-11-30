-- Prove2me | solution 1 for GlobalTheory.DualOpen.lift_of_chartAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:38:40.087434+00:00
-- url     : https://prove2.me/submissions/7cae4f99-b22b-4a06-a1d2-6f9628ed4ebf

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsIsoSpMapDnFst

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DualOpen
variable {S : Scheme.{0}}
variable (A : Over S) [GrpObj A] {U : Over S} (M : LB (A ⊗ U).left)
variable {A M}
omit [GrpObj A]
namespace GlobalTheory.DualOpen
theorem _root_.solution {C C' : Type} [CommRing C] [IsLocalRing C] [CommRing C'] [Nontrivial C'] (s : Sp C ⟶ S)
    (φ : C →+* C') (hφ : Function.Surjective φ) (N : LB (A ⊗ Over.mk s).left) (h : ChartAt A M N)
    (u₀ : Over.mk (spMap φ ≫ s) ⟶ U) (h₀ : Same A N M (ptMap s φ) u₀) :
    ∃ u : Over.mk s ⟶ U, Same A N M (𝟙 _) u := by
  obtain ⟨W, hW⟩ := h
  refine (hW _ (𝟙 _)).2 fun z ↦ ?_
  haveI : IsLocalRing C' := IsLocalRing.of_surjective' φ hφ
  haveI : IsLocalHom φ := IsLocalHom.of_surjective φ hφ
  have h1 := (hW _ (ptMap s φ)).1 ⟨u₀, h₀⟩ (IsLocalRing.closedPoint C')
  have h2 : IsLocalRing.closedPoint C ∈ (W : TopologicalSpace.Opens (PrimeSpectrum C)) := by
    rw [← IsLocalRing.comap_closedPoint φ]; exact h1
  have h3 := (IsLocalRing.closedPoint_mem_iff (R := C) W).1 h2
  rw [h3]; trivial
end GlobalTheory.DualOpen
