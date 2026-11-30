-- Prove2me | solution 1 for PositivityTheory.KB.BlockEvaluationBounds.AlternatingWeights.rot_rev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:37:10.770479+00:00
-- url     : https://prove2.me/submissions/9f88a4c0-22cd-4bd3-b782-112aafb54161

import Definitions.hex_8b.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_WOneOdd
import Definitions.hex_22.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Weights
import Definitions.hex_0e.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_Weights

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
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockEvaluationBounds
open BlockInvariants BlockInvariants.AlternatingWeights
open PositivityTheory.KB.BlockEvaluationBounds.AlternatingWeights
variable {L : Type} [Field L] [NumberField L]
namespace PositivityTheory.KB.BlockEvaluationBounds.AlternatingWeights
theorem _root_.solution (q : ℕ) :
    (Fin.revPerm : Equiv.Perm (Fin q))⁻¹ * finRotate q * Fin.revPerm = (finRotate q)⁻¹ := by
  rcases q with _ | n
  · exact Subsingleton.elim _ _
  · rw [eq_inv_iff_mul_eq_one]
    ext i
    simp [Equiv.Perm.inv_def, finRotate_succ_apply, Fin.revPerm_apply, Fin.rev_add]
end PositivityTheory.KB.BlockEvaluationBounds.AlternatingWeights
