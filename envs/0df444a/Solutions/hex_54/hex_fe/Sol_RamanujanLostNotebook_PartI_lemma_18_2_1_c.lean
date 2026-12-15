-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_18_2_1_c
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T19:05:10.689568+00:00
-- url     : https://prove2.me/submissions/be8a9602-c875-426a-a690-c52e051c8751

import Definitions.hex_50.hex_cf.Def_RamanujanLostNotebook_PartI_ch18_ch18EllipticY
import Definitions.hex_b8.hex_48.Def_RamanujanLostNotebook_PartI_ch18_ch18EllipticZ
import Definitions.hex_62.hex_bd.Def_RNotes_PartI_Chapter18_Lemma_18_2_1_Moments
import Definitions.hex_a8.hex_df.Def_RNotes_PartI_Chapter18_Lemma_18_2_1_ThetaODE
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_18_2_1_c`

Title: Alternating hyperbolic moment of order 4.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Lemma 18.2.1, p. 399.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open RNotes.PartI.Chapter18.Lemma_18_2_1
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < ch18EllipticZ x ∧ 0 < ch18EllipticY x ∧
      Summable (fun n : ℕ => ((Nat.choose (2 * n) n : ℝ) ^ 2 / (16 : ℝ) ^ n) * x ^ n) ∧
      Summable (fun n : ℕ => ((Nat.choose (2 * n) n : ℝ) ^ 2 / (16 : ℝ) ^ n) * (1 - x) ^ n) ∧
      HasSum (fun n : ℕ => (-1 : ℝ) ^ n * ((2 * n + 1 : ℕ) : ℝ) ^ 4 / Real.sinh (((2 * n + 1 : ℕ) : ℝ) * ch18EllipticY x / 2))
        (ch18EllipticZ x ^ 5 * (1 - 6 * x + 5 * x ^ 2) * Real.sqrt x / 2) := by
  obtain ⟨hZ0, hY0, hsumm_x, hsumm_1x⟩ := ch18_lemma_prelude x hx0 hx1
  refine ⟨hZ0, hY0, hsumm_x, hsumm_1x, ?_⟩
  have hR2 : ∀ A Z : ℂ, (ch18R A Z 2).eval A = A * (Z^2 - 20*A^2) * (Z^2 - 4*A^2) := by
    intro A Z
    have e1 : ch18R A Z 1 =
        Polynomial.derivative (Polynomial.derivative Polynomial.X) * ch18Pol A Z +
          Polynomial.derivative Polynomial.X *
            (Polynomial.C (1/2) * Polynomial.derivative (ch18Pol A Z)) := rfl
    have e2 : ch18R A Z 2 =
        Polynomial.derivative (Polynomial.derivative (ch18R A Z 1)) * ch18Pol A Z +
          Polynomial.derivative (ch18R A Z 1) *
            (Polynomial.C (1/2) * Polynomial.derivative (ch18Pol A Z)) := rfl
    rw [e2, e1]
    simp [ch18Pol, Polynomial.derivative_pow, Polynomial.derivative_C]
    ring
  have h0 : ‖(0:ℂ)‖ < ch18Radius (ch18EllipticY x) := by
    rw [norm_zero]
    change (0:ℝ) < min (ch18EllipticY x / 4) 1
    exact lt_min (by linarith) one_pos
  have hev := (ch18_moment_eval hY0
      (((ch18EllipticZ x * Real.sqrt x / 2 : ℝ)) : ℂ) (ch18EllipticZ x : ℂ)
      (fun w hw => ch18_ode_first x hx0 hx1 hw)
      (fun w hw => ch18_ode_second x hx0 hx1 hw) 2 0 h0).1
  rw [ch18_G_zero x hx0 hx1, hR2] at hev
  have hsum := (ch18_coshMoment_zero hY0 2).1
  rw [show (2:ℕ) * 2 = 4 from rfl] at hsum
  have hval : (ch18CoshMoment (ch18EllipticY x) 2 0).re =
      ch18EllipticZ x ^ 5 * (1 - 6 * x + 5 * x ^ 2) * Real.sqrt x / 2 := by
    rw [hev]
    have hs : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
    have hc : (((ch18EllipticZ x * Real.sqrt x / 2 : ℝ)) : ℂ) *
        ((ch18EllipticZ x : ℂ)^2 - 20 * (((ch18EllipticZ x * Real.sqrt x / 2 : ℝ)) : ℂ)^2) *
        ((ch18EllipticZ x : ℂ)^2 - 4 * (((ch18EllipticZ x * Real.sqrt x / 2 : ℝ)) : ℂ)^2) =
        (((ch18EllipticZ x * Real.sqrt x / 2) *
          (ch18EllipticZ x ^ 2 - 20 * (ch18EllipticZ x * Real.sqrt x / 2) ^ 2) *
          (ch18EllipticZ x ^ 2 - 4 * (ch18EllipticZ x * Real.sqrt x / 2) ^ 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc, Complex.ofReal_re]
    linear_combination
      (ch18EllipticZ x ^ 5 * Real.sqrt x / 2 * (5 * (Real.sqrt x ^ 2 + x) - 6)) * hs
  rw [hval] at hsum
  exact hsum
