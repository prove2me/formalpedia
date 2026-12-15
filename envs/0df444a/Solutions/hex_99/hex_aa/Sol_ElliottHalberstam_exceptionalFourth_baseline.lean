-- Prove2me | solution 1 for ElliottHalberstam.exceptionalFourth_baseline
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:29:02.886036+00:00
-- url     : https://prove2.me/submissions/7edaeeec-dd53-4e90-8f25-549cc30967d7

import Mathlib
import Definitions.hex_f1.hex_a6.Def_EH_Level05005
import Theorems.hex_88.hex_c0.Thm_ElliottHalberstam_sum_inv_totient_le_sq
import Theorems.hex_46.hex_f7.Thm_ElliottHalberstam_totient_mul_E_le_four
import Theorems.hex_b6.hex_dc.Thm_ElliottHalberstam_primeWindow_E_le

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem E_nonneg (x q : ℕ) : 0 ≤ E x q :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

end ElliottHalberstam
end

section
open Finset
open scoped Classical

namespace ElliottHalberstam

theorem primeWindow_subset (σ θ : ℝ) (x : ℕ) :
    primeWindow σ θ x ⊆ Icc 1 ⌊(x : ℝ) ^ θ⌋₊ := by
  intro q hq
  simp only [primeWindow, mem_Ioc, mem_Icc] at hq ⊢
  omega

theorem primeCut_le {θ : ℝ} (hθ : θ ≤ 1) {x : ℕ} (hx : 2 < x) :
    (⌊(x : ℝ) ^ θ⌋₊ : ℝ) ≤ x := by
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  exact (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg x) θ)).trans
    ((Real.rpow_le_rpow_of_exponent_le hx1 hθ).trans_eq (Real.rpow_one _))

theorem primeWindow_mem {σ θ : ℝ} (hθ : θ ≤ 1) {x : ℕ} (hx : 2 < x)
    {q : ℕ} (hq : q ∈ primeWindow σ θ x) : 1 ≤ q ∧ q ≤ x := by
  obtain ⟨h, h'⟩ := mem_Icc.mp (primeWindow_subset σ θ x hq)
  exact ⟨h, h'.trans (Nat.cast_le.mp (primeCut_le hθ hx))⟩

end ElliottHalberstam
end

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution {σ θ : ℝ} (hθ : θ ≤ 1) (A : ℝ) {x : ℕ} (hx : 2 < x) :
    exceptionalFourth σ θ A x ≤ 55296 * (Real.log x ^ 5 * (x : ℝ) ^ (4 - 3 * σ)) := by
  let S := exceptionalModuli σ θ A x
  have hx' : (2 : ℝ) < x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hs : ∑ q ∈ S, E x q ≤ 32 * x * Real.log x ^ 2 := by
    calc
      _ ≤ ∑ q ∈ S, (q.totient : ℝ)⁻¹ * (4 * x) := by
        refine sum_le_sum fun q hq ↦ ?_
        obtain ⟨h1, h2⟩ := primeWindow_mem hθ hx (mem_filter.mp hq).1
        have hp : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 h1
        rw [inv_mul_eq_div, le_div_iff₀ hp, mul_comm]
        exact totient_mul_E_le_four h1 h2
      _ ≤ 8 * Real.log x ^ 2 * (4 * x) := by
        rw [← sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity))
          (sum_inv_totient_le_sq hx' (primeCut_le hθ hx))
        exact fun q hq ↦ primeWindow_subset σ θ x (mem_filter.mp hq).1
      _ = _ := by ring
  let M := 12 * Real.log x * (x : ℝ) ^ (1 - σ)
  have hm : 0 ≤ M := by unfold M; positivity
  calc
    _ ≤ ∑ q ∈ S, M ^ 3 * E x q := by
      refine sum_le_sum fun q hq ↦ ?_
      rw [show 4 = 3 + 1 from rfl, pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (E_nonneg x q)
        (primeWindow_E_le hθ hx (mem_filter.mp hq).1) 3) (E_nonneg x q)
    _ ≤ M ^ 3 * (32 * x * Real.log x ^ 2) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
      have he : (x : ℝ) ^ (4 - 3 * σ) = ((x : ℝ) ^ (1 - σ)) ^ 3 * x := by
        rw [show 4 - 3 * σ = (1 - σ) * (3 : ℕ) + 1 by push_cast; ring,
          Real.rpow_add hx0, Real.rpow_mul_natCast hx0.le, Real.rpow_one]
      unfold M
      rw [he]
      ring
