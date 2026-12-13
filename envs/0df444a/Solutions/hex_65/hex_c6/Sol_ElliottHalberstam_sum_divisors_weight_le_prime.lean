-- Prove2me | solution 1 for ElliottHalberstam.sum_divisors_weight_le_prime
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:01:13.824981+00:00
-- url     : https://prove2.me/submissions/a2b62e69-b412-430e-baf4-473408d6340f

import Mathlib
import Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam
import Theorems.hex_fe.hex_be.Thm_ElliottHalberstam_sum_multiples_eq

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical
theorem solution (Q : ℕ) (P : ℕ → ℝ) (hP : ∀ d, 0 ≤ P d) :
    ∑ q ∈ Icc 1 Q, ((q.totient : ℝ))⁻¹ * ∑ d ∈ q.divisors with 2 ≤ d, P d ≤
      ∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹ *
        ∑ d ∈ Icc 2 (Q / k), ((d.totient : ℝ))⁻¹ * P d := by
  simp_rw [mul_sum]
  rw [sum_comm' (t' := Icc 2 Q) (s' := fun d ↦ (Icc 1 Q).filter (d ∣ ·))
    (f := fun q d ↦ ((q.totient : ℝ))⁻¹ * P d)]
  swap
  · intro q d
    simp only [mem_Icc, mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨hdq, _⟩, hd⟩
      exact ⟨⟨⟨h1, h2⟩, hdq⟩, hd, (Nat.le_of_dvd (by omega) hdq).trans h2⟩
    · rintro ⟨⟨⟨h1, h2⟩, hdq⟩, hd, _⟩
      exact ⟨⟨h1, h2⟩, ⟨hdq, by omega⟩, hd⟩
  calc ∑ d ∈ Icc 2 Q, ∑ q ∈ Icc 1 Q with d ∣ q, ((q.totient : ℝ))⁻¹ * P d
      = ∑ d ∈ Icc 2 Q, ∑ k ∈ Icc 1 (Q / d), (((d * k).totient : ℝ))⁻¹ * P d := by
        refine sum_congr rfl fun d hd ↦ ?_
        exact sum_multiples_eq (by have := (mem_Icc.1 hd).1; omega) Q
          (fun q ↦ ((q.totient : ℝ))⁻¹ * P d)
    _ ≤ ∑ d ∈ Icc 2 Q, ∑ k ∈ Icc 1 (Q / d),
          ((k.totient : ℝ))⁻¹ * (((d.totient : ℝ))⁻¹ * P d) := by
        refine sum_le_sum fun d hd ↦ sum_le_sum fun k hk ↦ ?_
        have hd1 : 0 < d := by have := (mem_Icc.1 hd).1; omega
        have hk1 : 0 < k := (mem_Icc.1 hk).1
        have hφd : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.2 hd1
        have hφk : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.2 hk1
        rw [← mul_assoc, ← mul_inv, mul_comm (k.totient : ℝ)]
        refine mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ?_) (hP d)
        exact_mod_cast Nat.totient_super_multiplicative d k
    _ = _ := by
        refine sum_comm' fun d k ↦ ?_
        simp only [mem_Icc]
        constructor
        · rintro ⟨⟨h2, hdQ⟩, hk1, hk⟩
          have := (Nat.le_div_iff_mul_le (by omega)).1 hk
          refine ⟨⟨h2, (Nat.le_div_iff_mul_le hk1).2 (by linarith)⟩, hk1, ?_⟩
          nlinarith
        · rintro ⟨⟨h2, hd⟩, hk1, hkQ⟩
          have := (Nat.le_div_iff_mul_le hk1).1 hd
          refine ⟨⟨h2, by nlinarith⟩, hk1, (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)⟩
