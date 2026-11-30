-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.shape_eval_zero_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:34:31.808631+00:00
-- url     : https://prove2.me/submissions/cdfb09c1-80ff-4cdf-9e44-11768f767bd2

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution : ShapeEvalZero := by
  intro q lam2 tau c
  unfold shapePoly LD.boxesOfContent
  rw [eval_prod, Finset.prod_eq_zero_iff, Finset.card_ne_zero]
  constructor
  · rintro ⟨a, -, ha⟩
    rw [eval_prod, Finset.prod_eq_zero_iff] at ha
    obtain ⟨j, hj, hj0⟩ := ha
    rw [Finset.mem_Ico] at hj
    simp only [eval_sub, eval_X, eval_C] at hj0
    exact ⟨a, by rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩ <;> omega⟩
  · rintro ⟨a, ha⟩
    rw [Finset.mem_filter] at ha
    refine ⟨a, Finset.mem_univ _, ?_⟩
    rw [eval_prod, Finset.prod_eq_zero_iff]
    refine ⟨(c + a.val).toNat, ?_, ?_⟩
    · rw [Finset.mem_Ico]; omega
    · simp only [eval_sub, eval_X, eval_C]; omega
end Formalism.CohomologicalDescent.BinaryFormsExample
