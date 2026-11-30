-- Prove2me | solution 1 for SensitivityLocalNumericGateBridge.gateRow_congr_recipe_at
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:01:27.726132+00:00
-- url     : https://prove2.me/submissions/836f1341-dc92-42fb-adfd-c4ce99997bb5

import Definitions.hex_e5.hex_d8.Def_Sensitivity214439_Phase0_Solutions_RankedBooleanConstruction
import Definitions.hex_85.hex_85.Def_Sensitivity214439_Phase0_Solutions_SocketGateConstruction
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Range
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SensitivityJointEvents
end SensitivityJointEvents
namespace SensitivityLocalConfigurationCoverage
end SensitivityLocalConfigurationCoverage
namespace SensitivityLocalNumeric
end SensitivityLocalNumeric
namespace SensitivityLocalNumericGateBridge
end SensitivityLocalNumericGateBridge
namespace SensitivityProfile456
end SensitivityProfile456
namespace SensitivityRankMapCheckpoint
end SensitivityRankMapCheckpoint
namespace SensitivityRankedConstruction
end SensitivityRankedConstruction


/-! The truncated numeric targets agree with the actual gates at every
strict rank. No equality of the loose-rank predicates is asserted. -/
open SensitivityLocalNumericGateBridge
open scoped Classical
open SensitivityRankedConstruction SensitivityProfile456 SensitivityJointEvents
variable {V S I Color : Type} {L core : ℕ}


theorem _root_.solution
    (row : RowFamily I Color L) (guards : GuardFamily V S)
    (first second : GateRecipe S L) (j : Fin L)
    (hsoft : first.soft j = second.soft j) (hhard : first.hard j = second.hard j)
    (hallow : first.allowance j = second.allowance j)
    (htarget : ∀ f, f ≤ first.allowance j → first.targets j f = second.targets j f)
    (v : V) (x : ((V × S) × I) → Bool) :
    gateRow row guards first v j x ↔ gateRow row guards second v j x  := by
  unfold gateRow
  rw [hsoft, hhard, hallow]
  refine and_congr_right (fun h => and_congr_right (fun _ => ?_))
  rw [htarget _ (hallow ▸ h)]


