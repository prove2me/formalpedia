-- Prove2me | solution 1 for ElliottHalberstam.primeWindow_E_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:28:00.284684+00:00
-- url     : https://prove2.me/submissions/8734a1a1-6f32-4181-8cb9-bf441c1f1922

import Mathlib
import Definitions.hex_f1.hex_a6.Def_EH_Level05005
import Theorems.hex_9a.hex_30.Thm_ElliottHalberstam_le_totient_mul
import Theorems.hex_9c.hex_33.Thm_ElliottHalberstam_natLog_add_one_le
import Theorems.hex_46.hex_f7.Thm_ElliottHalberstam_totient_mul_E_le_four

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
theorem solution {σ θ : ℝ} (hθ : θ ≤ 1) {x : ℕ} (hx : 2 < x)
    {q : ℕ} (hq : q ∈ primeWindow σ θ x) :
    E x q ≤ 12 * Real.log x * (x : ℝ) ^ (1 - σ) := by
  obtain ⟨h₁, h₂⟩ := primeWindow_mem hθ hx hq
  have hx' : (2 : ℝ) < x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hc : (x : ℝ) ^ σ ≤ q := (Nat.lt_of_floor_lt (mem_Ioc.mp hq).1).le
  have ht : (q : ℝ) ≤ (q.totient : ℝ) * ((Nat.log 2 q + 1 : ℕ) : ℝ) := by
    exact_mod_cast le_totient_mul q
  have hq' := ht.trans (mul_le_mul_of_nonneg_left
    (natLog_add_one_le hx' (by exact_mod_cast h₂ : (q : ℝ) ≤ x)) (Nat.cast_nonneg _))
  have he : (x : ℝ) ^ σ * (x : ℝ) ^ (1 - σ) = x := by
    rw [← Real.rpow_add hx0, show σ + (1 - σ) = 1 by ring, Real.rpow_one]
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hx0 σ)
  calc
    _ ≤ q.totient * (3 * Real.log x) * E x q :=
      mul_le_mul_of_nonneg_right (hc.trans hq') (E_nonneg x q)
    _ = 3 * Real.log x * (q.totient * E x q) := by ring
    _ ≤ 3 * Real.log x * (4 * x) :=
      mul_le_mul_of_nonneg_left (totient_mul_E_le_four h₁ h₂) (by positivity)
    _ = _ := by
      linear_combination -12 * Real.log x * he
