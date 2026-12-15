-- Prove2me | solution 1 for ElliottHalberstam.ehLevel_of_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:23:34.3787+00:00
-- url     : https://prove2.me/submissions/1902cb07-d1fa-44b8-921e-f11f47353ade

import Mathlib
import Definitions.hex_56.hex_e8.Def_EH_BasicMore
import Definitions.hex_cf.hex_7f.Def_EH_Basic

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

/-- Modulo `1` every prime lies in the one residue class, so `E(x; 1) = 0`. -/
theorem E_one (x : ℕ) : E x 1 = 0 := by
  have h (a : ZMod 1) : primeCountingMod x 1 a = Nat.primeCounting x := by
    rw [primeCountingMod, filter_true_of_mem fun p _ ↦ Subsingleton.elim _ _,
      Nat.primesLE_card_eq_primeCounting]
  simp [E, h]

end ElliottHalberstam
end

open Finset Real ArithmeticFunction
open ElliottHalberstam
theorem solution {θ : ℝ} (hθ : θ ≤ 0) : EHLevel θ := by
  intro A _
  refine ⟨1, one_pos, fun x hx ↦ ?_⟩
  have hfl : ⌊(x : ℝ) ^ θ⌋₊ ≤ 1 :=
    have h1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
    Nat.floor_le_one_of_le_one (rpow_le_one_of_one_le_of_nonpos h1 hθ)
  have hsum : ∑ q ∈ Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q = 0 := by
    refine sum_eq_zero fun q hq ↦ ?_
    obtain rfl : q = 1 := by simp only [mem_Icc] at hq; omega
    exact E_one x
  rw [hsum]
  have : (0 : ℝ) < Real.log x := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  positivity
