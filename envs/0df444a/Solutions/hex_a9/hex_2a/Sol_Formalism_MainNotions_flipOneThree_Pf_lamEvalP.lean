-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.lamEvalP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:37:34.495014+00:00
-- url     : https://prove2.me/submissions/6cd8a153-6bbb-4fad-a26f-ec907860507d

import Definitions.hex_00.hex_e1.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_QaWeightRowInd
import Definitions.hex_d5.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_BlockSubstitutionBlockEmb
import Theorems.hex_e2.hex_c6.Thm_Formalism_MainNotions_flipOneThree_Pf_qa_eval_lcoef
import Theorems.hex_f0.hex_15.Thm_Formalism_MainNotions_flipOneThree_Pf_block_substitution_blockEmb
import Theorems.hex_ef.hex_e5.Thm_Formalism_MainNotions_flipOneThree_Pf_qa_lamOf_apply
import Theorems.hex_c2.hex_7c.Thm_Formalism_MainNotions_flipOneThree_Pf_qa_eval_map_block

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution : LamEvalP := by
  classical
  intro K _ r L v t
  rw [qa_lamOf_apply, map_mul, block_substitution_blockEmb, block_substitution_blockEmb, qa_eval_lcoef, map_mul,
    qa_eval_map_block, qa_eval_map_block]
  rfl
end Formalism.MainNotions.flipOneThree.Pf
