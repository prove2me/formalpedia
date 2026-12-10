-- Prove2me | solution 1 for SingularityLab.Scalar.classical_focusing
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-10T17:43:32.880656+00:00
-- url     : https://prove2.me/submissions/d87faf67-6cb2-4601-b45c-93a6dc43be28

import Mathlib
import Theorems.hex_d3.hex_72.Thm_SingularityLab_Scalar_budget_focusing


/-!
# SG-01 §2.1: classical limit `a = 0`

With `a = 0` the budget lemma reduces to the standard one-dimensional focusing statement:
initial contraction `W 0 = 1`, `W' 0 = -κ < 0` and pointwise concavity `W'' ≤ 0` (wherever
`W > 0`) force a zero of `W` in `(0, 1/κ]`.

Scope.  The budget criterion relaxes only the *pointwise concavity* hypothesis of this scalar
comparison problem: `W'' ≤ a W` with `a ≥ 0` replaces `W'' ≤ 0`, at the price of the finite-interval
budget `∫₀ᵀ a < κ`, `1 ≤ (κ - ∫₀ᵀ a) T`, which couples `a` to the prescribed initial contraction `κ`
and to the interval length `T`.  Nothing here weakens any other hypothesis of the
Hawking–Penrose theorem (chronology, generic condition, trapped set, global causal structure).
-/

namespace SingularityLab.Scalar

open Set intervalIntegral

variable {W W' W'' : ℝ → ℝ} {T κ : ℝ}



/-- **Classical focusing on `[0,T]`** (instance `a = 0` of `budget_focusing`):
`W 0 = 1`, `W' 0 = -κ`, `W'' ≤ 0` where `W > 0` on `[0,T]`, and `1 ≤ κ T` give a zero in `(0,T]`. -/
private 
theorem classical_focusing_of_le
    (hW : ∀ t, HasDerivAt W (W' t) t) (hW' : ∀ t, HasDerivAt W' (W'' t) t)
    (hW''c : Continuous W'')
    (hκ : 0 < κ) (hlen : 1 ≤ κ * T)
    (hW0 : W 0 = 1) (hW'0 : W' 0 = -κ)
    (hconc : ∀ t ∈ Icc 0 T, 0 < W t → W'' t ≤ 0) :
    ∃ t ∈ Ioc 0 T, W t = 0 := by
  have hA : ∫ _ in (0)..T, (0 : ℝ) = 0 := intervalIntegral.integral_zero
  refine budget_focusing (a := fun _ => 0) hW hW' hW''c continuousOn_const
    (fun _ _ => le_rfl) hW0 hW'0 ?_ ?_ ?_
  · intro t ht hWt
    simpa using hconc t ht hWt
  · rw [hA]; exact hκ
  · rw [hA, sub_zero]; exact hlen





end SingularityLab.Scalar

open Set Filter Topology MeasureTheory intervalIntegral
variable {W W' W'' : ℝ → ℝ} {T κ : ℝ}
open SingularityLab.Scalar in
theorem solution
    (hW : ∀ t, HasDerivAt W (W' t) t) (hW' : ∀ t, HasDerivAt W' (W'' t) t)
    (hW''c : Continuous W'')
    (hκ : 0 < κ) (hW0 : W 0 = 1) (hW'0 : W' 0 = -κ)
    (hconc : ∀ t ∈ Icc 0 κ⁻¹, 0 < W t → W'' t ≤ 0) :
    ∃ t ∈ Ioc 0 κ⁻¹, W t = 0 :=
  classical_focusing_of_le hW hW' hW''c hκ (by rw [mul_inv_cancel₀ hκ.ne']) hW0 hW'0 hconc
