-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.wPad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:59:00.830061+00:00
-- url     : https://prove2.me/submissions/094e35aa-1563-46b4-a43a-91abb2e5c8bd

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_22.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Weights
import Theorems.hex_48.hex_39.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_alt_comp
import Theorems.hex_8f.hex_6d.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_tmR_comp_pad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped Kronecker
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open AlternatingWeights
namespace PositivityTheory.KB.BlockInvariants
theorem _root_.solution : WPad := by
  intro L _ _ n M q hnm x
  rw [AT, AT, alt_comp, tmR_comp_pad hnm]
end PositivityTheory.KB.BlockInvariants
