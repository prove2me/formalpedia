-- Prove2me | solution 1 for ThreePrimes.sum_min_block_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:26:13.504331+00:00
-- url     : https://prove2.me/submissions/74411128-edf6-46ed-a9a8-9d4262c81cce

import Mathlib
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod
import Theorems.hex_28.hex_76.Thm_ThreePrimes_sum_min_spaced_le
import Theorems.hex_85.hex_63.Thm_ThreePrimes_le_distInt_mul

open Finset ElliottHalberstam
open ThreePrimes
theorem solution {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {Y : ℝ} (hY : 0 ≤ Y) (g : ℤ → ℝ)
    (hgY : ∀ h, g h ≤ Y) (hgd : ∀ h, g h * distInt (α * h) ≤ 1) (B : ℤ) (t : Finset ℤ)
    (ht : t ⊆ Ioc B (B + (q / 2 : ℕ))) :
    ∑ h ∈ t, g h ≤ 2 * Y + 4 * q * (1 + Real.log (2 * q)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hδ : (0 : ℝ) < 1 / (2 * q) := by positivity
  have hδ1 : 1 / (2 * (q : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hsep : ∀ h ∈ t, ∀ h' ∈ t, h ≠ h' → 1 / (2 * q) ≤ distInt (α * h - α * h') := by
    intro h hh h' hh' hne
    have hb := ht hh
    have hb' := ht hh'
    simp only [mem_Ioc] at hb hb'
    have hdq : 2 * |h - h'| ≤ q := by
      have : (2 : ℤ) * ((q / 2 : ℕ) : ℤ) ≤ q := by
        have := Nat.mul_div_le q 2
        omega
      rcases abs_cases (h - h') with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> omega
    have := le_distInt_mul (by omega) hcop hα (sub_ne_zero.2 hne) hdq
    rwa [show α * ((h - h' : ℤ) : ℝ) = α * h - α * h' by push_cast; ring] at this
  have := sum_min_spaced_le (fun h : ℤ ↦ α * h) t hδ hδ1 hsep hY g (fun h _ ↦ hgY h)
    (fun h _ ↦ hgd h)
  simp only [one_div_one_div] at this
  calc ∑ h ∈ t, g h
      ≤ 2 * Y + 2 / (1 / (2 * q)) * (1 + Real.log (2 * q)) := this
    _ = 2 * Y + 4 * q * (1 + Real.log (2 * q)) := by field_simp; ring
