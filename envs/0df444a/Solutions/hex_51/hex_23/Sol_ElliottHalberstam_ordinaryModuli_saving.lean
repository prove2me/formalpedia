-- Prove2me | solution 1 for ElliottHalberstam.ordinaryModuli_saving
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:24:37.144586+00:00
-- url     : https://prove2.me/submissions/c44b92dc-a108-4897-a202-9b5af6540322

import Mathlib
import Definitions.hex_f3.hex_69.Def_EH_ExceptionalModuli
import Theorems.hex_88.hex_c0.Thm_ElliottHalberstam_sum_inv_totient_le_sq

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
theorem solution {σ θ A : ℝ} (hθ : θ ≤ 1) {x : ℕ} (hx : 2 < x) :
    ∑ q ∈ primeWindow σ θ x \ exceptionalModuli σ θ A x, E x q ≤
      8 * x / Real.log x ^ A := by
  let S := primeWindow σ θ x \ exceptionalModuli σ θ A x
  have hx' : (2 : ℝ) < x := by exact_mod_cast hx
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hw : ∑ q ∈ S, (q.totient : ℝ)⁻¹ ≤ 8 * Real.log x ^ 2 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity))
      (sum_inv_totient_le_sq hx' (primeCut_le hθ hx))
    exact fun q hq ↦ primeWindow_subset σ θ x (mem_sdiff.mp hq).1
  calc
    _ ≤ ∑ q ∈ S, (q.totient : ℝ)⁻¹ * (x / Real.log x ^ (A + 2)) := by
      refine sum_le_sum fun q hq ↦ ?_
      obtain ⟨h, hn⟩ := mem_sdiff.mp hq
      have hp : (0 : ℝ) < q.totient := by
        exact_mod_cast Nat.totient_pos.2 (primeWindow_mem hθ hx h).1
      rw [inv_mul_eq_div, le_div_iff₀ hp, mul_comm]
      exact le_of_not_gt fun ht ↦ hn (mem_filter.mpr ⟨h, ht⟩)
    _ ≤ 8 * Real.log x ^ 2 * (x / Real.log x ^ (A + 2)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hw (by positivity)
    _ = _ := by
      rw [Real.rpow_add hl, Real.rpow_two]
      field_simp
