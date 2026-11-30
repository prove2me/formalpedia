-- Prove2me | solution 1 for MarkovScattering.Spacetime.cycleShell_minkowski
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:21:31.978739+00:00
-- url     : https://prove2.me/submissions/12bf2c4d-1bf5-456e-a35f-79f8c5119319

import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
open MarkovScattering.Spacetime
namespace MarkovScattering.Spacetime
theorem cycleEnergy_pos (η : ℝ) : 0 < cycleEnergy η :=
  add_pos (Real.exp_pos _) (Real.exp_pos _)
theorem cycleNeighbors_ne (n : ℕ) (hn : 3 ≤ n) (x : ZMod n) :
    x + 1 ≠ x - 1 := by
  intro h
  have htwo : (2 : ZMod n) = 0 := by
    have h' := (eq_sub_iff_add_eq.mp h)
    have h'' : x + 2 = x + 0 := by
      have h11 : (1 : ZMod n) + 1 = 2 := by norm_num
      simpa only [add_assoc, h11, add_zero] using h'
    exact add_left_cancel h''
  have hd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by exact_mod_cast htwo)
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega
theorem cycleShell_eq (n : ℕ) (hn : 3 ≤ n) (η : ℝ) (x : ZMod n) :
    cycleShell n η x = (Real.exp η + Real.exp (-η), Real.exp η - Real.exp (-η)) := by
  have h := cycleNeighbors_ne n hn x
  apply Prod.ext
  · rfl
  · change cycleEnergy η * cycleDrift n η x = _
    simp [cycleDrift, cycleKernel, cycleWeight, h, Ne.symm h, ← sub_div,
      mul_div_cancel₀ _ (cycleEnergy_pos η).ne']
theorem cycleShell_hyperbolic (n : ℕ) (hn : 3 ≤ n) (η : ℝ) (x : ZMod n) :
    cycleShell n η x = (2 * Real.cosh η, 2 * Real.sinh η) := by
  rw [cycleShell_eq n hn, Real.cosh_eq, Real.sinh_eq]
  congr 1 <;> ring
end MarkovScattering.Spacetime

theorem solution (n : ℕ) (hn : 3 ≤ n) (η : ℝ) (x : ZMod n) :
    0 < (cycleShell n η x).1 ∧ cycleMinkowskiSquare (cycleShell n η x) = 4 := by
  refine ⟨cycleEnergy_pos η, ?_⟩
  rw [cycleShell_hyperbolic n hn]
  change (2 * Real.cosh η) ^ 2 - (2 * Real.sinh η) ^ 2 = 4
  calc
    _ = 4 * (Real.cosh η ^ 2 - Real.sinh η ^ 2) := by ring
    _ = 4 := by rw [Real.cosh_sq_sub_sinh_sq, mul_one]
