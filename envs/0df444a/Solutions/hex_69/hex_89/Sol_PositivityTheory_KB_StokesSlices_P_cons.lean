-- Prove2me | solution 1 for PositivityTheory.KB.StokesSlices.P_cons
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:19:55.33722+00:00
-- url     : https://prove2.me/submissions/5650183b-edef-46f3-a2d6-ff16eb87820f

import Definitions.hex_e8.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SumInsertNth
import Definitions.hex_4c.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_PInsertNth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.StokesSlices
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace PositivityTheory.KB.StokesSlices
theorem _root_.solution {q : ℕ} (y : Fin (q + 2) → V) (s : Fin q → ℝ) :
    y 0 + ∑ j, (Fin.cons (1 - ∑ k, s k) s : Fin (q + 1) → ℝ) j • (y j.succ - y 0) =
      y 1 + ∑ j, s j • (y j.succ.succ - y 1) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one]
  have key : ∀ j : Fin q, s j • (y j.succ.succ - y 0) = s j • (y j.succ.succ - y 1) + s j • (y 1 - y 0) := by
    intro j
    rw [← smul_add]
    congr 1
    abel
  rw [Finset.sum_congr rfl (fun j _ => key j), Finset.sum_add_distrib, ← Finset.sum_smul, sub_smul, one_smul]
  abel
end PositivityTheory.KB.StokesSlices
