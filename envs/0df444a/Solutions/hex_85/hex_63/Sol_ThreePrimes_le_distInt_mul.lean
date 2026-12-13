-- Prove2me | solution 1 for ThreePrimes.le_distInt_mul
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:18:56.587866+00:00
-- url     : https://prove2.me/submissions/0ed51d45-2a1a-4346-aa0c-540e5a81ce31

import Mathlib
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod

open Finset ElliottHalberstam
open ThreePrimes
theorem solution {α : ℝ} {a : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {d : ℤ} (hd0 : d ≠ 0) (hdq : 2 * |d| ≤ q) :
    1 / (2 * q) ≤ distInt (α * d) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set z := round (α * d)
  have hne : a * d - z * q ≠ 0 := by
    intro h
    have hdvd : (q : ℤ) ∣ a * d := ⟨z, by linarith⟩
    have hqd : (q : ℤ) ∣ d := hcop.symm.dvd_of_dvd_mul_left hdvd
    have := Int.le_of_dvd (abs_pos.2 hd0) ((dvd_abs _ _).2 hqd)
    have : (0 : ℤ) < |d| := abs_pos.2 hd0
    omega
  have h1 : (1 : ℝ) ≤ |((a * d - z * q : ℤ) : ℝ)| := by
    have := Int.one_le_abs hne
    exact_mod_cast this
  have h2 : (1 : ℝ) / q ≤ |(a : ℝ) * d / q - z| := by
    have e : (a : ℝ) * d / q - z = ((a * d - z * q : ℤ) : ℝ) / q := by
      push_cast; field_simp
    rw [e, abs_div, abs_of_pos hq0]
    exact div_le_div_of_nonneg_right h1 hq0.le
  have hd' : 2 * |(d : ℝ)| ≤ q := by exact_mod_cast hdq
  have h3 : |α * d - (a : ℝ) * d / q| ≤ 1 / (2 * q) := by
    have e : α * d - (a : ℝ) * d / q = (α - a / q) * d := by ring
    rw [e, abs_mul]
    calc |α - a / q| * |(d : ℝ)| ≤ 1 / (q : ℝ) ^ 2 * (q / 2) :=
          mul_le_mul hα (by linarith) (abs_nonneg _) (by positivity)
      _ = 1 / (2 * q) := by field_simp
  have h4 : distInt (α * d) = |α * d - z| := rfl
  rw [h4]
  have : |(a : ℝ) * d / q - z| ≤ |α * d - z| + |α * d - (a : ℝ) * d / q| := by
    calc |(a : ℝ) * d / q - z| = |(α * d - z) - (α * d - (a : ℝ) * d / q)| := by ring_nf
      _ ≤ |α * d - z| + |α * d - (a : ℝ) * d / q| := abs_sub _ _
  have : (1 : ℝ) / q = 1 / (2 * q) + 1 / (2 * q) := by field_simp; ring
  linarith
