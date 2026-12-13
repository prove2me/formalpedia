-- Prove2me | solution 1 for HollandLeinhardt.choose_sq_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:38:43.643677+00:00
-- url     : https://prove2.me/submissions/cbe01903-5984-48d5-b058-84dabe33ad52

import Mathlib
import Definitions.hex_ff.hex_a3.Def_HL_Theorem

section
open Finset

namespace HollandLeinhardt

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vandermonde's identity in the form used to pass between (14.17) and its grouped form:
`∑_{j=0}^{k} C(g-k,k-j) C(k,j) = C(g,k)` when `k ≤ g`. -/
theorem sum_choose_overlap {g k : ℕ} (hk : k ≤ g) :
    ∑ j ∈ range (k + 1), (g - k).choose (k - j) * k.choose j = g.choose k := by
  have h := Nat.add_choose_eq k (g - k) k
  rw [Nat.add_sub_cancel' hk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => k.choose a * (g - k).choose b)] at h
  rw [h]; exact sum_congr rfl fun j _ => mul_comm _ _

end HollandLeinhardt
end

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)
omit [DecidableEq V] in
theorem solution (x : ℝ) :
    ((Fintype.card V).choose k : ℝ) * x * ((Fintype.card V).choose k) =
      ∑ j ∈ range (k + 1), ((Fintype.card V).choose k *
        (Fintype.card V - k).choose (k - j) * k.choose j : ℝ) * x := by
  rcases le_or_gt k (Fintype.card V) with hk | hk
  · have := sum_choose_overlap hk
    have h' : (∑ j ∈ range (k + 1), ((Fintype.card V - k).choose (k - j) * k.choose j : ℝ)) =
        (Fintype.card V).choose k := by exact_mod_cast this
    rw [show ((Fintype.card V).choose k : ℝ) * x * ((Fintype.card V).choose k) =
        (∑ j ∈ range (k + 1), ((Fintype.card V - k).choose (k - j) * k.choose j : ℝ)) *
          ((Fintype.card V).choose k * x) by rw [h']; ring, sum_mul]
    exact sum_congr rfl fun j _ => by ring
  · simp [Nat.choose_eq_zero_of_lt hk]
