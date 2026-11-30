-- Prove2me | solution 1 for PositivityTheory.KB.BlockEvaluationBounds.AlternatingWeights.tmC_inv_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:37:11.766497+00:00
-- url     : https://prove2.me/submissions/012bc9d2-55aa-42da-bab2-66352f1633c6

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
theorem _root_.solution {N q : ℕ} (ρ : Equiv.Perm (Fin q)) (w0 : InfinitePlace L) (Y : Fin q → HS L N) :
    tmC ρ⁻¹ (fun _ => w0) Y = star (tmC ρ (fun _ => w0) Y) := by
  unfold tmC
  rw [if_pos (fun _ => rfl), if_pos (fun _ => rfl)]
  simp only [ContinuousMultilinearMap.sum_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, LinearMap.coe_toContinuousLinearMap', star_sum, star_prod]
  refine Fintype.sum_equiv (Equiv.arrowCongr ρ (Equiv.refl _)) _ _ (fun b => ?_)
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp only [ent, mat, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_id, Function.comp_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  have hh := ((Y i).2 w0).apply (b i) (b (ρ⁻¹ i))
  simp only [Matrix.of_apply] at hh ⊢
  simp only [id, Equiv.symm_apply_apply, ← Equiv.Perm.inv_def]
  have e : ρ⁻¹ (ρ i) = i := by simp
  rw [e]
  exact hh.symm
end PositivityTheory.KB.BlockEvaluationBounds.AlternatingWeights
