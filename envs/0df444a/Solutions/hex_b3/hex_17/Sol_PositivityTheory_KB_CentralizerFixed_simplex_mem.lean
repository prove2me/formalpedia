-- Prove2me | solution 1 for PositivityTheory.KB.CentralizerFixed.simplex_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:59:40.235903+00:00
-- url     : https://prove2.me/submissions/3152a071-5afa-4b4f-8258-f5f5d280bf5f

import Definitions.hex_f2.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_TSpan
import Definitions.hex_2a.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_RealSmulPosSemidef
import Theorems.hex_95.hex_ef.Thm_PositivityTheory_KB_CentralizerFixed_pos_convex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.CentralizerFixed
namespace PositivityTheory.KB.CentralizerFixed
theorem _root_.solution {L : Type} [Field L] [NumberField L] {N q : ℕ} (y : Fin (q + 1) → Pos L N)
    (t : Fin q → ℝ) (h0 : ∀ j, 0 ≤ t j) (h1 : ∑ j, t j ≤ 1) :
    (y 0).1 + ∑ j, t j • ((y j.succ).1 - (y 0).1) ∈ Pos L N := by
  let c : Fin (q + 1) → ℝ := Fin.cons (1 - ∑ j, t j) t
  have e : (y 0).1 + ∑ j, t j • ((y j.succ).1 - (y 0).1) = ∑ i, c i • (y i).1 := by
    rw [Fin.sum_univ_succ]
    simp only [c, Fin.cons_zero, Fin.cons_succ, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      sub_smul, one_smul]
    abel
  rw [e]
  refine (pos_convex L N).sum_mem (fun i _ => ?_) ?_ (fun i _ => (y i).2)
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp only [c, Fin.cons_zero]; linarith
    · simp only [c, Fin.cons_succ]; exact h0 j
  · rw [Fin.sum_univ_succ]
    simp only [c, Fin.cons_zero, Fin.cons_succ]
    ring
end PositivityTheory.KB.CentralizerFixed
