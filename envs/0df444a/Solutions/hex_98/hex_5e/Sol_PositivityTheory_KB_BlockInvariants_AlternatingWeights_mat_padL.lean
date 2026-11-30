-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.AlternatingWeights.mat_padL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:27:02.080445+00:00
-- url     : https://prove2.me/submissions/c07ec86f-6b96-443d-a29a-86d7187e3058

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_22.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Weights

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
theorem _root_.solution (n M : ℕ) (h : HS L n) (w : InfinitePlace L) : mat (padL n M h) w = padM (mat h w) := rfl
end PositivityTheory.KB.BlockInvariants.AlternatingWeights
