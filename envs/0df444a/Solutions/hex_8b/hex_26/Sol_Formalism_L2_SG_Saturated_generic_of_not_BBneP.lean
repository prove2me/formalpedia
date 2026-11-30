-- Prove2me | solution 1 for Formalism.L2.SG.Saturated.generic_of_not_BBneP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T06:40:02.129078+00:00
-- url     : https://prove2.me/submissions/aa6d7048-a03d-4796-9269-629579112be4

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Saturated
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E} {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T}
namespace Formalism.L2.SG.Saturated
theorem _root_.solution {g : ℕ} {F' : LFlag S r T'} (hI : MplusIndep Λ F g F') (hL : IsLift Λ F)
    (hF : IsFixedConv Λ g F)
    (hadm : IsAdmissible Λ g F F') (h : ∀ P, ¬ BBneP Λ g F F' P) : IsGeneric Λ g F F' := by
  obtain ⟨ξ, hξ⟩ := hadm
  refine Exists.intro ξ (And.intro hξ (fun P => And.intro (fun hg => ?_) (fun hg => ?_)))
  · by_contra hne
    exact h P (And.intro (fun _ ξ' hξ' heq => hne (heq.trans (hI hL hF P hg ξ' ξ hξ' hξ))) (fun hg' => absurd hg hg'))
  · by_contra hne
    exact h P (And.intro (fun hg' => absurd hg' hg) (fun _ => hne))
end Formalism.L2.SG.Saturated
