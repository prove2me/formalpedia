-- Prove2me | solution 1 for GlobalTheory.ultrametric_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:36:57.700279+00:00
-- url     : https://prove2.me/submissions/73fcca1e-a17c-464a-8936-ffc075281c94

import Mathlib
import Definitions.hex_f8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UltrametricRootLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Polynomial
namespace GlobalTheory
theorem _root_.solution {K : Type} [Field K] (w : AbsoluteValue K ℝ)
    (hw : ∀ x y, w (x + y) ≤ max (w x) (w y)) {ι : Type*} (s : Finset ι) (f : ι → K)
    (C : ℝ) (hC : 0 ≤ C) : (∀ i ∈ s, w (f i) ≤ C) → w (∑ i ∈ s, f i) ≤ C := by
  classical
  refine Finset.induction_on s ?_ ?_
  · intro _; simp [hC]
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact (hw _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
end GlobalTheory
