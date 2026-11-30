-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.extS_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:34:17.340545+00:00
-- url     : https://prove2.me/submissions/9b0f6ec9-5bb8-46f0-acf7-5263639754df

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems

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
theorem _root_.solution {V n : ℕ} (e : Fin V ↪ Fin n) :
    extS e (fun _ => Slot.base) = fun _ => Slot.base := by
  funext v
  by_cases h : ∃ j, e j = v
  · obtain ⟨j, rfl⟩ := h
    unfold extS
    rw [e.injective.extend_apply]
  · unfold extS
    rw [Function.extend_apply' _ _ _ h]
end Formalism.MainNotions.G.LatticeSystems
