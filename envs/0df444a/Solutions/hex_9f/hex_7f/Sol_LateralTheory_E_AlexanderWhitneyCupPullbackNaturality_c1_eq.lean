-- Prove2me | solution 1 for LateralTheory.E.AlexanderWhitneyCupPullbackNaturality.c1_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:46:45.223524+00:00
-- url     : https://prove2.me/submissions/c0264fcf-5450-4467-8fba-794b2659c0c2

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_6d.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_IsChernClassCocycle
import Theorems.hex_56.hex_7e.Thm_GlobalTheory_EtC_pick_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.AlexanderWhitneyCupPullbackNaturality
variable (hE : LeafEvPull)
include hE
namespace LateralTheory.E.AlexanderWhitneyCupPullbackNaturality
theorem _root_.solution (hX : ChernClassExists) (hU : ChernClassUnique) {q : ℕ} [NeZero q] {E : Spc} (L : E ⟶ ofCat (glCat 1)) (h : Inv q E)
    (γ : Cocycle ((chains (ZMod q)).obj E) (res _ (tw q 1)) 2) (hγ : IsChernClassCocycle q L γ) : c1 q L = CohomologyClass.mk γ := by
  obtain ⟨α0, hα0⟩ := hX q L h
  obtain ⟨β, hβ, hβp⟩ : ∃ β : Cocycle ((chains (ZMod q)).obj E) (res _ (tw q 1)) 2, CohomologyClass.mk β = c1 q L ∧ IsChernClassCocycle q L β :=
    pick_spec (P := fun c => ∃ β : Cocycle ((chains (ZMod q)).obj E) (res _ (tw q 1)) 2, CohomologyClass.mk β = c ∧ IsChernClassCocycle q L β)
      ⟨_, α0, rfl, hα0⟩
  rw [← hβ]
  exact hU q L h β γ hβp hγ
end LateralTheory.E.AlexanderWhitneyCupPullbackNaturality
