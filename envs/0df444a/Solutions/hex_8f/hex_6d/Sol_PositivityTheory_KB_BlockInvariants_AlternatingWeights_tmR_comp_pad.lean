-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.AlternatingWeights.tmR_comp_pad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:49:52.008134+00:00
-- url     : https://prove2.me/submissions/0d5b65f9-c326-4c1b-aa79-273ed00dae28

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_22.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Weights
import Theorems.hex_5d.hex_96.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_tmC_pad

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
open PositivityTheory.KB.BlockInvariants.AlternatingWeights
variable {L : Type} [Field L] [NumberField L]
namespace PositivityTheory.KB.BlockInvariants.AlternatingWeights
theorem _root_.solution {L : Type} [Field L] [NumberField L] {n M q : ℕ} (hnm : n ≤ M) (x : Pat L q) :
    (tmR (N := M) x.1 x.2.1 x.2.2).compContinuousLinearMap (fun _ => padL n M) = tmR (N := n) x.1 x.2.1 x.2.2 := by
  ext Y
  cases h : x.2.2 <;> simp [tmR, tmC_pad hnm]
end PositivityTheory.KB.BlockInvariants.AlternatingWeights
