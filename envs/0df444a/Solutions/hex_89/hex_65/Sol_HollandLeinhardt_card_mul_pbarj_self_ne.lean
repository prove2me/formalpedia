-- Prove2me | solution 1 for HollandLeinhardt.card_mul_pbarj_self_ne
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:37:56.398776+00:00
-- url     : https://prove2.me/submissions/6dcceab9-37b2-4e13-8201-70478426a311

import Mathlib
import Definitions.hex_ff.hex_a3.Def_HL_Theorem
import Theorems.hex_47.hex_e1.Thm_HollandLeinhardt_card_pairsWith
import Theorems.hex_5c.hex_a9.Thm_HollandLeinhardt_pairsWith_self

section
open Finset MeasureTheory ProbabilityTheory

namespace HollandLeinhardt

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)

section Indicators

variable {μ k cls}
variable (hcls : ∀ K u, MeasurableSet {ω | cls ω K = u})
include hcls

end Indicators

lemma card_mul_pbarj (j : ℕ) (u v : ι) :
    ((Fintype.card V).choose k * (Fintype.card V - k).choose (k - j) * k.choose j : ℝ) *
      pbarj μ k cls j u v = ∑ p ∈ pairsWith V k j, P2 μ cls p.1 p.2 u v := by
  unfold pbarj
  rcases eq_or_ne ((Fintype.card V).choose k * (Fintype.card V - k).choose (k - j) *
    k.choose j : ℝ) 0 with h | h
  · have : pairsWith V k j = ∅ := by
      rw [← card_eq_zero, card_pairsWith]; exact_mod_cast h
    rw [this, sum_empty, h, zero_mul]
  · exact mul_div_cancel₀ _ h

end HollandLeinhardt
end

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)
theorem solution {u v : ι} (huv : u ≠ v) :
    ((Fintype.card V).choose k * (Fintype.card V - k).choose (k - k) * k.choose k : ℝ) *
      pbarj μ k cls k u v = 0 := by
  rw [card_mul_pbarj, pairsWith_self, sum_map]
  refine sum_eq_zero fun K _ => ?_
  have : {ω | cls ω K = u ∧ cls ω K = v} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    rintro rfl; exact huv
  change μ.real {ω | cls ω K = u ∧ cls ω K = v} = 0
  rw [this, measureReal_empty]
