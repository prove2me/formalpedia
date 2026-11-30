-- Prove2me | solution 1 for SensitivityLocalNumericGateBridge.phase0_gate_agrees
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:20:54.11215+00:00
-- url     : https://prove2.me/submissions/cd428068-5440-49ee-8de8-24b618f26eef

import Definitions.hex_69.hex_95.Def_Sensitivity214439_Phase0_Solutions_CheckpointRankMapConstruction
import Definitions.hex_88.hex_7c.Def_Sensitivity214439_Phase0_Solutions_LocalNumericGateBridge
import Definitions.hex_ae.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LocalNumericRecurrence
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
open SensitivityLocalNumeric SensitivityRankMapCheckpoint SensitivityLocalConfigurationCoverage


theorem _root_.solution (row : RowFamily I Color 12) (guards : GuardFamily V Unit) :
    AgreeAbove (gateRow row guards (unaryRecipe phase0.soft phase0.hard phase0Allowance phase0.lo))
      (gateRow row guards phase0Recipe) 5  := by
  have hs : phase0.soft = phase0Soft := by
    funext j; revert j; decide
  have hh : phase0.hard = phase0Hard := by
    funext j; revert j; decide
  have ht : ∀ j : Fin 12, 5 ≤ j.val → ∀ f : Fin 8, f.val ≤ phase0Allowance j → phase0.lo j f.val = phase0Target j f.val := by
    decide +kernel
  have hb : ∀ j : Fin 12, phase0Allowance j < 8 := by decide
  intro v j hj x
  rw [hs, hh]
  unfold gateRow phase0Recipe unaryRecipe
  refine and_congr_right (fun h => and_congr_right (fun _ => ?_))
  have h8 : guardCount row guards v (phase0Soft j) x < 8 := lt_of_le_of_lt h (hb j)
  have := ht j hj ⟨_, h8⟩ h
  simp only at this ⊢
  rw [this]


