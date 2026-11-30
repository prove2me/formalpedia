-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.wOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:49:55.992136+00:00
-- url     : https://prove2.me/submissions/0cb7405c-1392-4466-9e97-60d801ce7d6f

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_22.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Weights
import Theorems.hex_36.hex_4a.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_alt_zero
import Theorems.hex_1d.hex_b3.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_tmC_perm
import Theorems.hex_14.hex_a7.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_sign_of_ncyc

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
theorem _root_.solution : WOne := by
  intro L _ _ N q x hq h1
  rw [AT]
  refine alt_zero _ x.1 (fun v => ?_) (sign_of_ncyc x.1 hq h1)
  cases h : x.2.2 <;> simp [tmR, tmC_perm]
end PositivityTheory.KB.BlockInvariants
