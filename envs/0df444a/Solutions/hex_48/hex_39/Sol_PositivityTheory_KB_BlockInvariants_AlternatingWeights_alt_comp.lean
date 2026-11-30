-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.AlternatingWeights.alt_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:37:08.804074+00:00
-- url     : https://prove2.me/submissions/485c137b-4f09-46a1-abed-203018894e97

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_22.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Weights
import Theorems.hex_09.hex_e0.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_alt_apply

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
theorem _root_.solution {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {q : ℕ} (f : ContinuousMultilinearMap ℝ (fun _ : Fin q => F) ℝ) (P : E →L[ℝ] F) :
    (ContinuousMultilinearMap.alternatization f).compContinuousLinearMap P =
      ContinuousMultilinearMap.alternatization (f.compContinuousLinearMap fun _ => P) := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, alt_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rfl
end PositivityTheory.KB.BlockInvariants.AlternatingWeights
