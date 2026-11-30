-- Prove2me | solution 1 for P2M_PositivityTheory_KB_BlockEvaluationBounds_AlternatingWeights_alt_zero__8b02a10a1d11
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:46:22.648865+00:00
-- url     : https://prove2.me/submissions/84225875-769b-44b1-88a6-76ef8b35a475

import Definitions.hex_8b.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_WOneOdd
import Definitions.hex_22.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Weights
import Definitions.hex_0e.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_Weights
import Theorems.hex_4d.hex_56.Thm_PositivityTheory_KB_BlockEvaluationBounds_AlternatingWeights_alt_relabel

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
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin q => E) ℝ) (σ : Equiv.Perm (Fin q))
    (hf : ∀ v, f (v ∘ σ) = -f v) (hs : Equiv.Perm.sign σ = 1) :
    ContinuousMultilinearMap.alternatization f = 0 := by
  have h2 := alt_relabel f (-f) σ (fun v => by
    rw [ContinuousMultilinearMap.neg_apply, hf, neg_neg])
  rw [hs, map_neg] at h2
  ext v
  have h3 := congrArg (fun F => F v) h2
  simp at h3
  simp
  linarith
end PositivityTheory.KB.BlockEvaluationBounds.AlternatingWeights
