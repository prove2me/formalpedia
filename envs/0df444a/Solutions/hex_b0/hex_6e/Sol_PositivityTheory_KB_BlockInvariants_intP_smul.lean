-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.intP_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:20:09.740139+00:00
-- url     : https://prove2.me/submissions/e89df35f-b41b-418a-b872-0eff265bfc06

import Definitions.hex_e5.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PadMHerm
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SimplexCompact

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
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.BlockInvariants
theorem _root_.solution {q : ℕ} (c : ℝ) (ω : Form (HS L N) q) :
    intP (fun h => c • ω h) = fun y => c * intP ω y := by
  funext y
  unfold intP intS
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  exact integral_const_mul c _
end PositivityTheory.KB.BlockInvariants
