-- Prove2me | solution 1 for HollandLeinhardt.integral_H_mul_H
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:08:48.477161+00:00
-- url     : https://prove2.me/submissions/04e6a2d9-5d03-4e2e-ac81-ad9d8446ba74

import Mathlib
import Definitions.hex_ff.hex_a3.Def_HL_Theorem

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

omit hcls [MeasurableSpace Ω] in
lemma H_eq_sum (u : ι) :
    H k cls u = fun ω => ∑ K ∈ subsets V k, {ω | cls ω K = u}.indicator (1 : Ω → ℝ) ω := by
  classical
  ext ω
  simp only [H, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  rw [Finset.sum_boole]

end Indicators

end HollandLeinhardt
end

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)
variable {μ k cls}
variable (hcls : ∀ K u, MeasurableSet {ω | cls ω K = u})
include hcls
theorem solution [IsProbabilityMeasure μ] (u v : ι) :
    μ[H k cls u * H k cls v] =
      ∑ p ∈ subsets V k ×ˢ subsets V k, P2 μ cls p.1 p.2 u v := by
  have : H k cls u * H k cls v = fun ω => ∑ p ∈ subsets V k ×ˢ subsets V k,
      ({ω | cls ω p.1 = u} ∩ {ω | cls ω p.2 = v}).indicator (1 : Ω → ℝ) ω := by
    ext ω
    simp only [H_eq_sum, Pi.mul_apply, sum_mul_sum, Set.inter_indicator_one]
    rw [← sum_product']
  rw [this, integral_finsetSum _ fun p _ =>
    (integrable_const 1).indicator ((hcls _ u).inter (hcls _ v))]
  refine sum_congr rfl fun p _ => ?_
  rw [integral_indicator_one ((hcls _ u).inter (hcls _ v))]
  rfl
