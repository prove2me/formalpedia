-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.HW.blkSig_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:40:34.442481+00:00
-- url     : https://prove2.me/submissions/6d1dcda2-a9d5-4b97-9db5-4cbc761f9b57

import Definitions.hex_4a.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousRepresentations_DerivExistsAllPosStatement
import Definitions.hex_59.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_OneParam
import Definitions.hex_e8.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousRepresentations_Blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
theorem solution (ε : Fin n → Bool) (s : Bool) (i : Fin (blkP ε s)) :
    blkSig ε ⟨s, i⟩ = (blkE ε s i : Fin n) := by 
  rfl
