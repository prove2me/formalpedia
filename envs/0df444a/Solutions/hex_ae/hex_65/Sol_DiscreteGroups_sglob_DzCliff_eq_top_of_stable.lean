-- Prove2me | solution 1 for DiscreteGroups.sglob.DzCliff.eq_top_of_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:07:25.744814+00:00
-- url     : https://prove2.me/submissions/b494b264-7302-46ec-afc4-9b3886948573

import Mathlib
import Definitions.hex_44.hex_7d.Def_Development_DiscreteGroups_GlobalIrreducibility_DzCliff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Polynomial
set_option linter.all false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzCliff
variable {W V : Type*} [Group W] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
namespace DiscreteGroups.sglob.DzCliff
theorem _root_.solution (ρ : Representation ℂ W V) (hρ : ρ.IsIrreducible) (S : Submodule ℂ V) (hS : S ≠ ⊥)
    (hst : ∀ σ : W, ∀ v ∈ S, ρ σ v ∈ S) : S = ⊤ := by
  let X : Subrepresentation ρ := ⟨S, fun σ v hv => hst σ v hv⟩
  rcases hρ.eq_bot_or_eq_top X with h | h
  · exact absurd (congrArg Subrepresentation.toSubmodule h) hS
  · exact congrArg Subrepresentation.toSubmodule h
end DiscreteGroups.sglob.DzCliff
