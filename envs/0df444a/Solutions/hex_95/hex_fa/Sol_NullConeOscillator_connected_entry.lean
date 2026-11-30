-- Prove2me | solution 1 for NullConeOscillator.connected_entry
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T09:25:32.155826+00:00
-- url     : https://prove2.me/submissions/65a9d835-4d9d-4cd2-87c4-0ea33b9bb80b

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring



namespace NullConeOscillator
open MvPolynomial
noncomputable section
variable {ι : Type*}
abbrev State (ι : Type*) := MvPolynomial ι ℂ

def vacuumValue (p : State ι) : ℂ := aeval (0 : ι → ℂ) p

def coordinate (width : ℂ) (i : ι) (p : State ι) : State ι :=
  C width * (X i * p + pderiv i p)

def square (width : ℂ) (i : ι) (p : State ι) : State ι :=
  coordinate width i (coordinate width i p)

def rotate (phase : ι → ℂ) : State ι →ₐ[ℂ] State ι :=
  bind₁ fun i => C (phase i) * X i

theorem commutator (i j : ι) [DecidableEq ι] (p : State ι) :
    pderiv i (X j * p) - X j * pderiv i p = if i = j then p else 0 := by
  by_cases h : i = j
  · subst j; simp
  · simp [h, Ne.symm h]

theorem vacuum_rotate (phase : ι → ℂ) (p : State ι) :
    vacuumValue (rotate phase p) = vacuumValue p := by
  simp [vacuumValue, rotate, aeval_bind₁]

theorem rotate_inverse (phase : ι → ℂ) (h : ∀ i, phase i ≠ 0) (p : State ι) :
    rotate (fun i => (phase i)⁻¹) (rotate phase p) = p := by
  unfold rotate
  rw [bind₁_bind₁]
  have gen (i : ι) : bind₁ (fun k => C (phase k)⁻¹ * X k) (C (phase i) * X i) = X i := by
    rw [map_mul, bind₁_C_right, bind₁_X_right, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ (h i), map_one, one_mul]
  simp only [gen, bind₁_X_left, AlgHom.id_apply]

theorem square_expansion (t : ℂ) (i : ι) (p : State ι) :
    square t i p = C (t ^ 2) *
      (X i ^ 2 * p + p + 2 * X i * pderiv i p + pderiv i (pderiv i p)) := by
  simp only [square, coordinate, map_add, pderiv_mul, pderiv_C, pderiv_X_self, map_pow, zero_mul, zero_add]
  ring

theorem centered_pair (t : ℂ) (i : ι) :
    square t i 1 - C (t ^ 2) = C (t ^ 2) * X i ^ 2 := by
  rw [square_expansion]
  simp only [pderiv_one, map_zero, mul_one, mul_zero, add_zero]
  ring

theorem vacuum_square (t : ℂ) (i : ι) (p : State ι) :
    vacuumValue (square t i p) =
      t ^ 2 * (vacuumValue p + vacuumValue (pderiv i (pderiv i p))) := by
  simp [square_expansion, vacuumValue]

private theorem second_pair (i j : ι) [DecidableEq ι] :
    pderiv i (pderiv i ((X j : State ι) ^ 2)) = if i = j then 2 else 0 := by
  by_cases h : i = j
  · subst j; simp [pow_two, ← one_add_one_eq_two]
  · simp [pow_two, h, Ne.symm h]

/-- The opposite rotation sits on the left of the annihilating insertion.
The disconnected product is explicitly subtracted at the same vacuum. -/
def connected (width phase : ι → ℂ) (i j : ι) : ℂ :=
  vacuumValue (rotate (fun k => (phase k)⁻¹)
    (square (width i) i (rotate phase (square (width j) j 1)))) -
    vacuumValue (square (width i) i 1) * vacuumValue (square (width j) j 1)

theorem checked_connected_entry [DecidableEq ι] (width phase : ι → ℂ) (i j : ι) :
    connected width phase i j = if i = j then 2 * width j ^ 4 * phase j ^ 2 else 0 := by
  have rotated : rotate phase (square (width j) j 1) =
      C ((width j) ^ 2 * phase j ^ 2) * X j ^ 2 + C ((width j) ^ 2) := by
    rw [eq_add_of_sub_eq (centered_pair (width j) j)]
    simp [rotate, mul_pow]
    ring
  simp only [connected, vacuum_rotate, rotated, vacuum_square, pderiv_one, map_zero, map_add,
    pderiv_C_mul, pderiv_C, add_zero, second_pair]
  by_cases h : i = j
  · subst j; simp [vacuumValue, ← one_add_one_eq_two]; ring
  · simp [h, vacuumValue]

end
end NullConeOscillator


theorem solution {ι : Type*} [DecidableEq ι] (width phase : ι → ℂ) (i j : ι) :
    let vacuum : MvPolynomial ι ℂ → ℂ := fun p => MvPolynomial.aeval (0 : ι → ℂ) p
    let coord : ℂ → ι → MvPolynomial ι ℂ → MvPolynomial ι ℂ := fun w i p =>
      MvPolynomial.C w * (MvPolynomial.X i * p + MvPolynomial.pderiv i p)
    let square : ℂ → ι → MvPolynomial ι ℂ → MvPolynomial ι ℂ :=
      fun w i p => coord w i (coord w i p)
    let rotate : (ι → ℂ) → MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
      fun phase => MvPolynomial.bind₁ (fun i => MvPolynomial.C (phase i) * MvPolynomial.X i)
    let connected : (ι → ℂ) → (ι → ℂ) → ι → ι → ℂ := fun w phase i j =>
      vacuum (rotate (fun k => (phase k)⁻¹)
        (square (w i) i (rotate phase (square (w j) j 1)))) -
      vacuum (square (w i) i 1) * vacuum (square (w j) j 1)
    connected width phase i j = if i = j then 2 * width j ^ 4 * phase j ^ 2 else 0 := by
  exact NullConeOscillator.checked_connected_entry width phase i j
