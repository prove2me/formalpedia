-- Prove2me | solution 1 for UpperTheory.V.Af.Fin.AlgMod.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:02:13.641841+00:00
-- url     : https://prove2.me/submissions/d9339519-471b-40e0-bdd3-971cc3f226c3

import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_ba.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_FormsFiniteAlt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Fin
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace UpperTheory.V.Af.Fin
namespace AlgMod
theorem _root_.solution {M : Type} [AddCommGroup M] [Module ℂ M] {S S' N : Submodule ℂ M} {T : Module.End ℂ M}
    (h : AlgMod S N T) (hS : S' ≤ S) : AlgMod S' N T := by
  obtain ⟨p, hp, hx⟩ := h
  exact ⟨p, hp, fun x hxS => hx x (hS hxS)⟩
end AlgMod
end UpperTheory.V.Af.Fin
