-- Prove2me | solution 1 for ElliottHalberstam.sum_sum_normSq_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:10:28.536437+00:00
-- url     : https://prove2.me/submissions/43cf2b06-3ead-4bd5-8c5b-1c5fb66a59cb

import Mathlib
import Definitions.hex_20.hex_86.Def_EH_LargeSieve

section
open Finset

namespace ElliottHalberstam

theorem eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  rw [eC, eC, eC, ← Complex.exp_add]; congr 1; push_cast; ring

theorem eC_neg (x : ℝ) : eC (-x) = (starRingEnd ℂ) (eC x) := by
  rw [eC, eC, ← Complex.exp_conj]; congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

variable {ι : Type*}

theorem normSq_trig_eq (α : ι → ℝ) (s : Finset ι) (b : ι → ℂ) (x : ℝ) :
    ((‖∑ r ∈ s, b r * eC (x * α r)‖ ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ s, ∑ r' ∈ s, b r * (starRingEnd ℂ) (b r') * eC (x * (α r - α r')) := by
  push_cast
  rw [← Complex.mul_conj', map_sum, sum_mul_sum]
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun r' _ ↦ ?_
  rw [map_mul, ← eC_neg, mul_sub, sub_eq_add_neg, eC_add]; ring

variable [DecidableEq ι]

end ElliottHalberstam
end

open Finset
open ElliottHalberstam
variable {ι : Type*}
theorem solution (α : ι → ℝ) (s : Finset ι) (b : ι → ℂ) (c : ℝ) (K : ℕ) :
    ((∑ k ∈ range K, ∑ l ∈ range K, ‖∑ r ∈ s, b r * eC ((c + k + l) * α r)‖ ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ s, ∑ r' ∈ s, b r * (starRingEnd ℂ) (b r') *
        (eC (c * (α r - α r')) * (∑ k ∈ range K, eC (k * (α r - α r'))) ^ 2) := by
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_sum, normSq_trig_eq]
  calc ∑ k ∈ range K, ∑ l ∈ range K, ∑ r ∈ s, ∑ r' ∈ s,
        b r * (starRingEnd ℂ) (b r') * eC ((c + k + l) * (α r - α r'))
      = ∑ k ∈ range K, ∑ r ∈ s, ∑ l ∈ range K, ∑ r' ∈ s,
        b r * (starRingEnd ℂ) (b r') * eC ((c + k + l) * (α r - α r')) :=
        sum_congr rfl fun k _ ↦ sum_comm
    _ = ∑ r ∈ s, ∑ k ∈ range K, ∑ l ∈ range K, ∑ r' ∈ s,
        b r * (starRingEnd ℂ) (b r') * eC ((c + k + l) * (α r - α r')) := sum_comm
    _ = ∑ r ∈ s, ∑ k ∈ range K, ∑ r' ∈ s, ∑ l ∈ range K,
        b r * (starRingEnd ℂ) (b r') * eC ((c + k + l) * (α r - α r')) :=
        sum_congr rfl fun r _ ↦ sum_congr rfl fun k _ ↦ sum_comm
    _ = ∑ r ∈ s, ∑ r' ∈ s, ∑ k ∈ range K, ∑ l ∈ range K,
        b r * (starRingEnd ℂ) (b r') * eC ((c + k + l) * (α r - α r')) :=
        sum_congr rfl fun r _ ↦ sum_comm
    _ = _ := by
        refine sum_congr rfl fun r _ ↦ sum_congr rfl fun r' _ ↦ ?_
        have hk : ∀ k l : ℕ, eC ((c + k + l) * (α r - α r')) = eC (c * (α r - α r')) *
            (eC (k * (α r - α r')) * eC (l * (α r - α r'))) := fun k l ↦ by
          rw [add_mul, add_mul, eC_add, eC_add]; ring
        simp_rw [hk]
        rw [sq, sum_mul_sum]
        simp only [mul_sum]
