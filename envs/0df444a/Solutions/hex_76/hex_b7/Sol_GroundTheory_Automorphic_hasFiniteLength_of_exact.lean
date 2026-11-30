-- Prove2me | solution 1 for GroundTheory.Automorphic.hasFiniteLength_of_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:24:09.526801+00:00
-- url     : https://prove2.me/submissions/5533cb05-284c-423c-b712-78b22d03bb99

import Mathlib
import Definitions.hex_dc.hex_d3.Def_GroundTheory_AutomorphicForms_FiniteLengthJacquet
import Definitions.hex_83.hex_13.Def_GroundTheory_AutomorphicForms_FiniteLengthPieces
import Definitions.hex_6c.hex_ff.Def_GroundTheory_AutomorphicForms_FiniteLengthSeries
import Theorems.hex_1e.hex_20.Thm_GroundTheory_Automorphic_IsSubquotient_of_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Function Parabolic
universe u
variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V}
variable {W U : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  {α : Representation ℂ G W} {γ : Representation ℂ G U}
namespace GroundTheory.Automorphic
theorem _root_.solution (f : Representation.IntertwiningMap α ρ)
    (g : Representation.IntertwiningMap ρ γ) (hf : Injective f) (hfg : Exact f g)
    (hA : HasFiniteLength α) (hC : HasFiniteLength γ) : HasFiniteLength ρ := by
  let f' := Representation.IntertwiningMap.equivLinearMapAsModule α ρ f
  let g' := Representation.IntertwiningMap.equivLinearMapAsModule ρ γ g
  have hf' : Injective f' := hf
  have hr : IsFiniteLength (MonoidAlgebra ℂ G) (LinearMap.range g') :=
    IsFiniteLength.of_injective hC (LinearMap.range g').injective_subtype
  have hex : Exact f' g'.rangeRestrict := by
    intro y
    have : g'.rangeRestrict y = 0 ↔ g y = 0 :=
      ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    rw [this]
    exact hfg y
  have hlen := Module.length_eq_add_of_exact f' g'.rangeRestrict hf' g'.surjective_rangeRestrict hex
  rw [HasFiniteLength, ← Module.length_ne_top_iff, hlen]
  exact WithTop.add_ne_top.2 ⟨Module.length_ne_top_iff.2 hA, Module.length_ne_top_iff.2 hr⟩
end GroundTheory.Automorphic
