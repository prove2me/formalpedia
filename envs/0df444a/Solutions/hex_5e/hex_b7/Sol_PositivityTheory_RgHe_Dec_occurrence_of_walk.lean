-- Prove2me | solution 1 for PositivityTheory.RgHe.Dec.occurrence_of_walk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:31:18.114591+00:00
-- url     : https://prove2.me/submissions/83b81316-0ff0-4d40-9ba1-3c22468ba24b

import Definitions.hex_62.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_FlipDecAlt
import Definitions.hex_88.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_OccurrenceOfWalk
import Theorems.hex_58.hex_40.Thm_PositivityTheory_RgHe_Dec_down

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.Dec
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition
variable {n : ℕ}
namespace PositivityTheory.RgHe.Dec
theorem _root_.solution (hL : StepL) (hM : StepM) (hB : Base) : Occ := by
  intro n ε lam ε' mu e hG hW
  obtain ⟨a, ha, ho⟩ := hB n ε lam ε' mu e hG hW
  exact down hL hM hG _ a rfl ha ho
end PositivityTheory.RgHe.Dec
