-- Prove2me | solution 1 for GlobalTheory.InverseEntryDifferentiability.det_differentiableAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:17:50.704214+00:00
-- url     : https://prove2.me/submissions/d9ff2147-8dcb-4647-8c59-1ecdc05f1f21

import Mathlib
import Definitions.hex_35.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvEntryDifferentiableAt
import Theorems.hex_b0.hex_2e.Thm_GlobalTheory_InverseEntryDifferentiability_prod_differentiableAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.InverseEntryDifferentiability
open Matrix
namespace GlobalTheory.InverseEntryDifferentiability
theorem _root_.solution {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {n : Type} [Fintype n] [DecidableEq n] (g : F → Matrix n n ℂ) (x : F)
    (hg : ∀ i j : n, DifferentiableAt ℂ (fun y : F => g y i j) x) :
    DifferentiableAt ℂ (fun y : F => (g y).det) x := by
  simp_rw [Matrix.det_apply']
  apply DifferentiableAt.fun_sum
  intro σ _
  apply DifferentiableAt.const_mul
  exact prod_differentiableAt (fun i y => g y (σ i) i) x Finset.univ (fun i _ => hg (σ i) i)
end GlobalTheory.InverseEntryDifferentiability
