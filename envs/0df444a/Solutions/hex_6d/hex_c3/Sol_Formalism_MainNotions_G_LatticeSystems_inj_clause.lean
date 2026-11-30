-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.inj_clause
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:41:07.139645+00:00
-- url     : https://prove2.me/submissions/4a0f154d-af33-4f52-ab84-e3b432686cf1

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution {O X : Type} [CommRing O] [AddCommGroup X] [Module O X]
    (Nst M M' : Submodule O X) (h : M' ≤ M) :
    Function.Injective (Submodule.mapQ (Submodule.comap M'.subtype Nst) (Submodule.comap M.subtype Nst)
      (Submodule.inclusion h) (fun _ hx => hx)) := by
  rw [injective_iff_map_eq_zero]
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    intro hx
    have h2 : (Submodule.Quotient.mk (Submodule.inclusion h x) :
        ↥M ⧸ Submodule.comap M.subtype Nst) = 0 := hx
    rw [Submodule.Quotient.mk_eq_zero] at h2
    rw [Submodule.Quotient.mk_eq_zero]
    exact h2
end Formalism.MainNotions.G.LatticeSystems
