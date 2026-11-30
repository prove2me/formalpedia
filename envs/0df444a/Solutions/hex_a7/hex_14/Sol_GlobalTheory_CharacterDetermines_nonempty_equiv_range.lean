-- Prove2me | solution 1 for GlobalTheory.CharacterDetermines.nonempty_equiv_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:51:15.984357+00:00
-- url     : https://prove2.me/submissions/bab55812-29e8-456d-bbc3-905ae7f0e0f7

import Mathlib
import Definitions.hex_2c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivOfCharacterEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CharacterDetermines
open Representation Module
variable {G V W V' W' : Type} [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
namespace GlobalTheory.CharacterDetermines
theorem _root_.solution {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (f : IntertwiningMap ρ σ) (q : Subrepresentation ρ)
    (h : IsCompl f.ker.toSubmodule q.toSubmodule) :
    Nonempty (q.toRepresentation.Equiv f.range.toRepresentation) := by
  let φ : q.toSubmodule →ₗ[ℂ] f.range.toSubmodule :=
    (f.toLinearMap.comp q.toSubmodule.subtype).codRestrict f.range.toSubmodule
      (fun v => LinearMap.mem_range_self _ _)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have ha' : f.toLinearMap (a : V) = 0 := congrArg Subtype.val ha
    have hk : (a : V) ∈ f.ker.toSubmodule := ha'
    exact Subtype.ext ((Submodule.disjoint_def.mp h.disjoint) _ hk a.2)
  have hsurj : Function.Surjective φ := by
    rintro ⟨w, v, rfl⟩
    have hv : v ∈ f.ker.toSubmodule ⊔ q.toSubmodule := by
      rw [h.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨k, hk, u, hu, hku⟩ := Submodule.mem_sup.mp hv
    refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
    have hk' : f.toLinearMap k = 0 := hk
    change f.toLinearMap u = f.toLinearMap v
    rw [← hku, map_add, hk', zero_add]
  let ψ : IntertwiningMap q.toRepresentation f.range.toRepresentation :=
    φ.intertwiningMap_of_isIntertwiningMap _ _ (by
      intro g v
      apply Subtype.ext
      change f.toLinearMap (ρ g (v : V)) = σ g (f.toLinearMap v)
      exact IntertwiningMap.isIntertwining _ _ f g v)
  exact ⟨ψ.ofBijective ⟨hinj, hsurj⟩⟩
end GlobalTheory.CharacterDetermines
