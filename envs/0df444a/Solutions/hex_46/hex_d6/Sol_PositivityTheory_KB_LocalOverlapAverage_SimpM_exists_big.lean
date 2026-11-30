-- Prove2me | solution 1 for PositivityTheory.KB.LocalOverlapAverage.SimpM.exists_big
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:38:45.347554+00:00
-- url     : https://prove2.me/submissions/55731a9c-5fc9-4546-a50c-72daffea28c5

import Mathlib
import Definitions.hex_70.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_SimpBdM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.LocalOverlapAverage PositivityTheory.KB.LocalOverlapAverage.SimpM
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
namespace PositivityTheory.KB.LocalOverlapAverage.SimpM
theorem _root_.solution {q : ℕ} (τ : Fin (q + 1) → ℝ) (hs : ∑ j, τ j = 1) : ∃ i, 1 / ((q : ℝ) + 1) ≤ τ i := by
  by_contra h
  push_neg at h
  have hlt : ∑ j, τ j < ∑ _j : Fin (q + 1), 1 / ((q : ℝ) + 1) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => h j
  rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  have hq : ((q : ℝ) + 1) ≠ 0 := by positivity
  push_cast at hlt
  rw [mul_one_div_cancel hq] at hlt
  exact lt_irrefl _ hlt
end PositivityTheory.KB.LocalOverlapAverage.SimpM
