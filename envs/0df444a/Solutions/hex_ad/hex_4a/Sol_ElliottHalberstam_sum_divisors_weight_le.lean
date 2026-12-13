-- Prove2me | solution 1 for ElliottHalberstam.sum_divisors_weight_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:16:25.639775+00:00
-- url     : https://prove2.me/submissions/d759f46c-cd78-45e2-85a8-3fa1bd027287

import Mathlib
import Definitions.hex_02.hex_0f.Def_EH_Conductor
import Theorems.hex_31.hex_fb.Thm_ElliottHalberstam_sum_inv_totient_multiples_le

open Finset
open ElliottHalberstam
theorem solution (Q : ℕ) (P : ℕ → ℝ) (hP : ∀ d, 0 ≤ P d) :
    ∑ q ∈ Icc 1 Q, ((q.totient : ℝ))⁻¹ * ∑ d ∈ q.divisors with 2 ≤ d, P d ≤
      (∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹) * ∑ d ∈ Icc 2 Q, ((d.totient : ℝ))⁻¹ * P d := by
  have h1 : ∀ q ∈ Icc 1 Q, ((q.totient : ℝ))⁻¹ * ∑ d ∈ q.divisors with 2 ≤ d, P d =
      ∑ d ∈ Icc 2 Q, if d ∣ q then ((q.totient : ℝ))⁻¹ * P d else 0 := by
    intro q hq
    have hq' := mem_Icc.1 hq
    rw [mul_sum, ← sum_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    constructor
    · rintro ⟨⟨hdq, _⟩, h2⟩
      exact ⟨⟨h2, (Nat.le_of_dvd (by omega) hdq).trans hq'.2⟩, hdq⟩
    · rintro ⟨⟨h2, _⟩, hdq⟩
      exact ⟨⟨hdq, by omega⟩, h2⟩
  rw [sum_congr rfl h1, sum_comm, mul_sum]
  refine sum_le_sum fun d hd ↦ ?_
  have hd2 := (mem_Icc.1 hd).1
  rw [← sum_filter, ← sum_mul]
  calc (∑ q ∈ Icc 1 Q with d ∣ q, ((q.totient : ℝ))⁻¹) * P d
      ≤ (((d.totient : ℝ))⁻¹ * ∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹) * P d :=
        mul_le_mul_of_nonneg_right (sum_inv_totient_multiples_le (by omega) Q) (hP d)
    _ = _ := by ring
