-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.quad_reindex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:50:25.509127+00:00
-- url     : https://prove2.me/submissions/490d83e4-a2aa-4167-96d9-2067d530cc64

import Mathlib
import Definitions.hex_10.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_MzMulEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Module
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
theorem _root_.solution {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (G : Matrix ι ι ℝ)
    (y : κ → ℝ) : y ⬝ᵥ (G.submatrix e.symm e.symm *ᵥ y) = (y ∘ e) ⬝ᵥ (G *ᵥ (y ∘ e)) := by
  simp only [dotProduct, mulVec, submatrix_apply, Function.comp_apply]
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← e.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
end PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
