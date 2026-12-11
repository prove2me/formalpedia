-- Prove2me | solution 1 for GRH.primitive_nonprincipal_corrected_prime_ramp_upper_windows_below_verified_line
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:40:38.970384+00:00
-- url     : https://prove2.me/submissions/f667cbee-4f07-4328-a32c-db07204c9fe1

import Mathlib
import Theorems.hex_92.hex_76.Thm_GRH_primitive_nonprincipal_corrected_prime_ramp_upper_windows_at_or_below_verified_line

open Finset ArithmeticFunction Set

theorem solution :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
      ∀ θ : ℝ, 1/2 < θ → θ < (0.8749570698:ℝ) → ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
        ∀ X : ℝ, 1 ≤ X → ∃ Y : ℝ, X ≤ Y ∧ ∀ y ∈ Icc Y (Y^(1+δ)),
          (∑ n ∈ range (⌊y⌋₊+1), vonMangoldt n * (χ (n:ZMod q)).re * max (y/(n:ℝ)-1) 0) +
              y * (deriv χ.LFunction 1 / χ.LFunction 1).re ≤ C*y^θ := by
  intro q _ χ hprim hne θ hθ hθ'
  exact GRH.primitive_nonprincipal_corrected_prime_ramp_upper_windows_at_or_below_verified_line
    q χ hprim hne θ hθ hθ'.le
