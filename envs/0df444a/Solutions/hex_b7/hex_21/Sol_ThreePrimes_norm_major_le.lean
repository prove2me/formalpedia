-- Prove2me | solution 1 for ThreePrimes.norm_major_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:22:03.717877+00:00
-- url     : https://prove2.me/submissions/c41e5894-6cfd-42d7-a71a-f2b66f7ed4af

import Mathlib
import Definitions.hex_80.hex_f8.Def_TP_ThreePrimes_Assembly
import Definitions.hex_c5.hex_56.Def_TP_ThreePrimes_PsiBounds
import Definitions.hex_94.hex_fc.Def_TP_ThreePrimes_Reduction

section
open Finset

namespace ElliottHalberstam

theorem eC_intCast (n : ℤ) : eC n = 1 := by
  rw [eC, ← Complex.exp_int_mul_two_pi_mul_I n]; congr 1; push_cast; ring

variable {ι : Type*}

variable [DecidableEq ι]

end ElliottHalberstam
end

section
open Finset Complex ArithmeticFunction

namespace ThreePrimes

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, ofReal_add]
  rw [← Complex.exp_add]
  ring_nf

end ThreePrimes
end

section
open Finset Complex ArithmeticFunction ElliottHalberstam

namespace ThreePrimes

theorem e_eq_eC (x : ℝ) : e x = eC x := by
  simp only [e, eC]
  congr 1
  push_cast
  ring

end ThreePrimes
end

section
open Finset ArithmeticFunction ElliottHalberstam

namespace ThreePrimes

theorem e_intCast_mul (n : ℕ) (k : ℤ) : e (n * k) = 1 := by
  rw [e_eq_eC, show ((n : ℝ) * k) = ((n * k : ℤ) : ℝ) by push_cast; ring]
  exact eC_intCast _

theorem S_add_int (N : ℕ) (α : ℝ) (k : ℤ) : S N (α + k) = S N α := by
  unfold S
  refine sum_congr rfl fun n _ ↦ ?_
  rw [mul_add, e_add, e_intCast_mul, mul_one]

theorem T_add_int (N : ℕ) (β : ℝ) (k : ℤ) : T N (β + k) = T N β := by
  unfold T
  refine sum_congr rfl fun n _ ↦ ?_
  rw [mul_add, e_add, e_intCast_mul, mul_one]

end ThreePrimes
end

section
open Finset ArithmeticFunction ElliottHalberstam
open scoped Classical

namespace ThreePrimes

theorem mem_arcIdx {P : ℕ} {x : Σ _ : ℕ, ℕ} :
    x ∈ arcIdx P ↔ 1 ≤ x.1 ∧ x.1 ≤ P ∧ x.2 < x.1 ∧ Nat.Coprime x.2 x.1 := by
  simp [arcIdx, and_assoc]

end ThreePrimes
end

open Finset ArithmeticFunction ElliottHalberstam Filter
open scoped ArithmeticFunction.Moebius Classical
open ThreePrimes
theorem solution {C A : ℝ} {N M L P : ℕ} (hN : 1 ≤ N)
    (hmaj : ∀ q : ℕ, 1 ≤ q → ∀ a : ℤ, IsCoprime a q → ∀ β : ℝ,
      ‖S N (a / q + β) - (((μ q : ℤ) : ℂ) / q.totient) * T N β‖ ≤
        q.totient * (C * N / Real.log N ^ A * (1 + 2 * Real.pi * |β| * N)) + q * Real.log N)
    (hC : 0 ≤ C) {x : Σ _ : ℕ, ℕ} (hx : x ∈ arcIdx P) {j : ℕ} (hj : j ∈ arc M N L x) :
    ‖S N (j / M) - cq x.1 * T N (j / M - x.2 / x.1)‖ ≤
      P * (C * N / Real.log N ^ A * (1 + 2 * Real.pi * L)) + P * Real.log N := by
  obtain ⟨hq1, hqP, -, hcop⟩ := mem_arcIdx.1 hx
  set y := (j : ℝ) / M - (x.2 : ℝ) / x.1 with hy
  set β := y - round y with hβ
  have hdist : |β| ≤ L / N := (mem_filter.1 hj).2
  have hS : S N (j / M) = S N (((x.2 : ℤ) : ℝ) / x.1 + β) := by
    have e : (j : ℝ) / M = (((x.2 : ℤ) : ℝ) / x.1 + β) + ((round y : ℤ) : ℝ) := by
      simp only [hβ, hy]; push_cast; ring
    rw [e, S_add_int]
  have hT : T N y = T N β := by
    have e : y = β + ((round y : ℤ) : ℝ) := by simp only [hβ]; ring
    rw [e, T_add_int]
  have h := hmaj x.1 hq1 x.2 (Nat.isCoprime_iff_coprime.2 hcop) β
  rw [hS, hT]
  refine h.trans ?_
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hE : 0 ≤ C * N / Real.log N ^ A := by
    have : 0 ≤ Real.log N ^ A := Real.rpow_nonneg hlog A
    positivity
  have hφ : (x.1.totient : ℝ) ≤ P := by
    exact_mod_cast (Nat.totient_le x.1).trans hqP
  have hqP' : (x.1 : ℝ) ≤ P := by exact_mod_cast hqP
  have hβN : |β| * N ≤ L := by
    rw [le_div_iff₀ hNr] at hdist; exact hdist
  have h1 : 1 + 2 * Real.pi * |β| * N ≤ 1 + 2 * Real.pi * L := by
    have := Real.pi_pos
    nlinarith
  have h2 : 0 ≤ 1 + 2 * Real.pi * |β| * N := by
    have := Real.pi_pos
    positivity
  calc (x.1.totient : ℝ) * (C * N / Real.log N ^ A * (1 + 2 * Real.pi * |β| * N)) +
        x.1 * Real.log N
      ≤ P * (C * N / Real.log N ^ A * (1 + 2 * Real.pi * L)) + P * Real.log N := by
        gcongr
