-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.weylTwoBlockMatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:01:14.472255+00:00
-- url     : https://prove2.me/submissions/fa24a756-a9a5-4c24-9c3c-abdff343d75d

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_22.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Weights
import Theorems.hex_48.hex_39.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_alt_comp
import Theorems.hex_3e.hex_dc.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_alt_smul
import Theorems.hex_87.hex_90.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_tmC_blk
import Theorems.hex_18.hex_a5.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_natpow_re
import Theorems.hex_3f.hex_25.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_natpow_im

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
theorem _root_.solution : WBlk := by
  intro L _ _ d n q x
  rw [AT, AT, alt_comp, ← alt_smul]
  congr 1
  ext Y
  cases h : x.2.2 <;> simp [tmR, tmC_blk, natpow_re, natpow_im]
end PositivityTheory.KB.BlockInvariants
