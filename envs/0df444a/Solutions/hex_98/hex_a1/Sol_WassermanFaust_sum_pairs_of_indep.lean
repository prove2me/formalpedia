-- Prove2me | solution 1 for WassermanFaust.sum_pairs_of_indep
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:08:48.755392+00:00
-- url     : https://prove2.me/submissions/b349ad43-b5f8-41e5-8c94-eacf0e6b11cb

import Mathlib
import Definitions.hex_36.hex_3e.Def_WF_Bernoulli

open Finset MeasureTheory ProbabilityTheory
open WassermanFaust
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)
omit [IsProbabilityMeasure μ] in
theorem solution (q : ι → ℝ)
    (hP₂ : ∀ K ∈ subsets V k, ∀ L ∈ subsets V k, K ≠ L → ∀ u v,
      P2 μ cls K L u v = q u * q v) (u v : ι) :
    ∑ p ∈ subsets V k ×ˢ subsets V k, P2 μ cls p.1 p.2 u v =
      ∑ K ∈ subsets V k, P2 μ cls K K u v +
        (Fintype.card V).choose k * (((Fintype.card V).choose k - 1 : ℕ) * (q u * q v)) := by
  rw [sum_product]
  have : ∀ K ∈ subsets V k, ∑ L ∈ subsets V k, P2 μ cls K L u v =
      P2 μ cls K K u v + ((Fintype.card V).choose k - 1 : ℕ) * (q u * q v) := by
    intro K hK
    rw [← add_sum_erase _ _ hK, sum_congr rfl fun L hL => hP₂ K hK L (mem_of_mem_erase hL)
      (ne_of_mem_erase hL).symm u v, sum_const, card_erase_of_mem hK, card_powersetCard,
      card_univ, nsmul_eq_mul]
  rw [sum_congr rfl this, sum_add_distrib, sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
