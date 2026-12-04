-- Prove2me | solution 1 for MinModulusMission.optimal_integer_tangent_for_fiber_moments
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-10-21T13:44:48.770192+00:00
-- url     : https://prove2.me/submissions/152f8885-76ff-49a7-8b90-68488e6904f8

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! Exact optimization of the integer tangent in a fiber second-moment bound.
This optimizes a proved counting interface; it does not bound collision costs. -/
set_option autoImplicit false
open scoped Classical

namespace OptimalMomentCalibration

def score (R P : ℚ) (t : ℕ) : ℚ :=
  2 * ((t : ℚ) * R - P) / ((t : ℚ) * ((t : ℚ) + 1))

theorem step (R P : ℚ) (t : ℕ) (ht : 1 ≤ t) :
    score R P t ≤ score R P (t+1) ↔ (t : ℚ) * R ≤ 2 * P := by
  have htq : (0 : ℚ) < t := by exact_mod_cast (show 0 < t by omega)
  have h1 : (0 : ℚ) < (t : ℚ) * ((t : ℚ)+1) := by positivity
  have h2 : (0 : ℚ) < ((t : ℚ)+1) * ((t : ℚ)+2) := by positivity
  unfold score
  push_cast
  rw [div_le_div_iff₀ h1 (by nlinarith [h2])]
  constructor
  · intro h
    by_contra hn
    have hn' : 0 < (t : ℚ)*R-2*P := by linarith
    nlinarith [mul_pos (show (0 : ℚ) < (t : ℚ)+1 by positivity) hn']
  · intro h
    nlinarith [mul_nonneg (show (0 : ℚ) ≤ (t : ℚ)+1 by positivity)
      (show 0 ≤ 2*P-(t : ℚ)*R by linarith)]

theorem optimum (R P : ℚ) (hR : 0 ≤ R) (u : ℕ) (hu : 1 ≤ u)
    (hlo : ((u : ℚ)-1)*R ≤ 2*P) (hhi : 2*P ≤ (u : ℚ)*R)
    (t : ℕ) (ht : 1 ≤ t) : score R P t ≤ score R P u := by
  have rising : ∀ k : ℕ, 1 ≤ k → k < u → score R P k ≤ score R P (k+1) := by
    intro k hk hku
    apply (step R P k hk).mpr
    have hkq : (k : ℚ) ≤ (u : ℚ)-1 := by exact_mod_cast (show (k : ℤ) ≤ (u : ℤ)-1 by omega)
    nlinarith [mul_nonneg (show 0 ≤ (u : ℚ)-1-k by linarith) hR]
  have falling : ∀ k : ℕ, u ≤ k → score R P (k+1) ≤ score R P k := by
    intro k huk
    have hk : 1 ≤ k := by omega
    have hkr : 2*P ≤ (k : ℚ)*R := by
      have hkq : (u : ℚ) ≤ k := by exact_mod_cast huk
      nlinarith [mul_nonneg (show 0 ≤ (k : ℚ)-u by linarith) hR]
    have hkp : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
    unfold score
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (show (0 : ℚ) ≤ (k : ℚ)+1 by positivity)
      (show 0 ≤ (k : ℚ)*R-2*P by linarith)]
  rcases le_total t u with htu | hut
  · have aux : ∀ k : ℕ, t ≤ k → k ≤ u → score R P t ≤ score R P k := by
      intro k htk
      induction k, htk using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ k htk ih =>
        intro hku
        exact le_trans (ih (by omega)) (rising k (by omega) (by omega))
    exact aux u htu le_rfl
  · induction t, hut using Nat.le_induction with
    | base => exact le_rfl
    | succ k huk ih => exact le_trans (falling k huk) (ih (by omega))

/-- An optimal positive integer tangent, with integer division. In the tie case
this chooses the larger of the two maximizers. -/
def calibration (R P : ℕ) : ℕ := 2*P/R+1

theorem calibration_optimal (R P : ℕ) (hR : 0 < R) (t : ℕ) (ht : 1 ≤ t) :
    score R P t ≤ score R P (calibration R P) := by
  apply optimum (R : ℚ) (P : ℚ) (by positivity) (calibration R P) (by
    exact Nat.succ_le_succ (Nat.zero_le _)) _ _ t ht
  · have h : (2*P/R)*R ≤ 2*P := Nat.div_mul_le_self (2*P) R
    have hq : (2*P/R : ℕ)*(R : ℚ) ≤ 2*(P : ℚ) := by exact_mod_cast h
    simpa [calibration] using hq
  · have h : 2*P ≤ R*(2*P/R+1) := Nat.le_of_lt (Nat.lt_mul_div_succ (2*P) hR)
    have hq : 2*(P : ℚ) ≤ (R : ℚ)*((2*P/R : ℕ)+1) := by exact_mod_cast h
    simpa [calibration, mul_comm] using hq

end OptimalMomentCalibration

theorem solution (R P t : ℕ) (hR : 0 < R) (ht : 1 ≤ t) :
    2 * ((t : ℚ) * R - P) / ((t : ℚ) * ((t : ℚ) + 1)) ≤
      2 * (((2*P/R+1 : ℕ) : ℚ) * R - P) /
        (((2*P/R+1 : ℕ) : ℚ) * (((2*P/R+1 : ℕ) : ℚ) + 1)) := by
  exact OptimalMomentCalibration.calibration_optimal R P hR t ht

#print axioms solution
