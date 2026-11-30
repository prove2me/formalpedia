-- Prove2me | solution 1 for PositivityTheory.KB.BlockEvaluationBounds.AlternatingWeights.alt_relabel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:36:59.97913+00:00
-- url     : https://prove2.me/submissions/0b22244c-5824-43e5-b7c1-8b601f0f073b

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
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}
    (f g : ContinuousMultilinearMap ℝ (fun _ : Fin q => E) ℝ) (τ : Equiv.Perm (Fin q))
    (h : ∀ v, f v = g (v ∘ τ)) :
    ContinuousMultilinearMap.alternatization f =
      ((Equiv.Perm.sign τ : ℤ) : ℝ) • ContinuousMultilinearMap.alternatization g := by
  ext v
  rw [ContinuousAlternatingMap.smul_apply, ContinuousMultilinearMap.alternatization_apply_apply,
    ContinuousMultilinearMap.alternatization_apply_apply, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun σ => ?_)
  simp only [Equiv.coe_mulRight, Equiv.Perm.sign_mul, h, Equiv.Perm.coe_mul, Function.comp_assoc]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs]
end PositivityTheory.KB.BlockEvaluationBounds.AlternatingWeights
