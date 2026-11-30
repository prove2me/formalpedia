-- Prove2me | solution 1 for NullConeRadial.connected_limit
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T09:30:14.171028+00:00
-- url     : https://prove2.me/submissions/03630011-8f5d-4337-901c-3f0f078b7cd6

import Theorems.hex_c1.hex_b9.Thm_NullConeGravity_graviton_pair_closed_form
import Definitions.hex_d3.hex_3b.Def_NullConeGravity_pairRadialData
import Definitions.hex_b9.hex_f5.Def_NullConeGravity_dilog
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
open NullConeGravity Filter
open scoped Topology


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

theorem connected_entry [DecidableEq ι] (width phase : ι → ℂ) (i j : ι) :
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

theorem single_mode_rotation [DecidableEq ι] (width phase : ι → ℂ) (i j : ι) :
    connected width (fun k => if k = i then phase i else 1) i j =
      connected width phase i j := by
  rw [connected_entry, connected_entry]
  by_cases h : i = j <;> simp [h]

end
end NullConeOscillator
namespace NullConeRadial
open NullConeGravity NullConeOscillator
noncomputable section

def width (s : ℝ) (k : ℕ) : ℂ := Real.sqrt (radialVar s k)
def phase (s : ℝ) (k : ℕ) : ℂ := Complex.exp (-Complex.I * (k + 1 : ℂ) / (s : ℂ))

theorem width_sq {s : ℝ} (hs : 0 < s) (k : ℕ) : width s k ^ 2 = (radialVar s k : ℂ) := by
  have h : 0 ≤ radialVar s k := by unfold radialVar; positivity
  unfold width
  exact_mod_cast Real.sq_sqrt h

theorem phase_norm (s : ℝ) (k : ℕ) : ‖phase s k‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.div_ofReal_re, Complex.mul_re]

theorem phase_sq (s : ℝ) (k : ℕ) :
    phase s k ^ 2 = Complex.exp (-2 * Complex.I * (k + 1 : ℂ) / (s : ℂ)) := by
  rw [phase, pow_two, ← Complex.exp_add]
  congr 1
  ring

theorem vacuum_variance {s : ℝ} (hs : 0 < s) {N : ℕ} (j : Fin N) :
    vacuumValue (square (width s j) j 1) = (radialVar s j : ℂ) := by
  rw [vacuum_square, width_sq hs]
  simp [vacuumValue]

def entry (s : ℝ) {N : ℕ} (i j : Fin N) : ℂ :=
  connected (fun k : Fin N => width s k) (fun k : Fin N => phase s k) i j

theorem entry_eq {s : ℝ} (hs : 0 < s) {N : ℕ} (i j : Fin N) :
    entry s i j = if i = j then pairTerm s j else 0 := by
  rw [entry, connected_entry]
  split_ifs
  · rw [show width s (j : ℕ) ^ 4 = (width s j ^ 2) ^ 2 by ring,
      width_sq hs, phase_sq, pairTerm]
  · rfl

/-- The left side is the connected, rotated vacuum correlation of the two quadratic
sources with all N radial modes. Physical mode number is the zero-based index plus one. -/
theorem finite_connected_overlap {s : ℝ} (hs : 0 < s) (N : ℕ) :
    (∑ i : Fin N, ∑ j : Fin N, entry s i j) = ∑ k ∈ Finset.range N, pairTerm s k := by
  simp only [entry_eq hs]
  simp [Fin.sum_univ_eq_sum_range]

theorem one_mode {s : ℝ} (hs : 0 < s) :
    entry s (0 : Fin 1) 0 = pairTerm s 0 := by simp [entry_eq hs]

theorem two_distinct_modes {s : ℝ} (hs : 0 < s) :
    entry s (0 : Fin 2) 1 = 0 := by simp [entry_eq hs]

end
end NullConeRadial

open scoped Topology
open NullConeGravity Filter
namespace NullConeRadial

/-- Compose the oscillator calculation with the exact accepted Eq. (4.33) series proof. -/
theorem checked_connected_limit {s : ℝ} (hs : 0 < s) :
    Tendsto (fun N => ∑ i : Fin N, ∑ j : Fin N, entry s i j) atTop
      (𝓝 (dilog (Complex.exp (-2 * Complex.I / (s : ℂ))) / (2 * (s : ℂ) ^ 2))) := by
  obtain ⟨absSum, value⟩ := graviton_pair_closed_form s hs
  simp only [finite_connected_overlap hs]
  rw [← value]
  exact absSum.of_norm.hasSum.tendsto_sum_nat

end NullConeRadial


theorem solution {s : ℝ} (hs : 0 < s) :
    Tendsto (fun N : ℕ => ∑ i : Fin N, ∑ j : Fin N,
      let vacuum : MvPolynomial (Fin N) ℂ → ℂ := fun p => MvPolynomial.aeval (0 : Fin N → ℂ) p
      let coord : ℂ → Fin N → MvPolynomial (Fin N) ℂ → MvPolynomial (Fin N) ℂ := fun w i p =>
        MvPolynomial.C w * (MvPolynomial.X i * p + MvPolynomial.pderiv i p)
      let square : ℂ → Fin N → MvPolynomial (Fin N) ℂ → MvPolynomial (Fin N) ℂ :=
        fun w i p => coord w i (coord w i p)
      let rotate : (Fin N → ℂ) → MvPolynomial (Fin N) ℂ →ₐ[ℂ] MvPolynomial (Fin N) ℂ :=
        fun phase => MvPolynomial.bind₁ (fun i => MvPolynomial.C (phase i) * MvPolynomial.X i)
      let connected : (Fin N → ℂ) → (Fin N → ℂ) → Fin N → Fin N → ℂ := fun w phase i j =>
        vacuum (rotate (fun k => (phase k)⁻¹)
          (square (w i) i (rotate phase (square (w j) j 1)))) -
        vacuum (square (w i) i 1) * vacuum (square (w j) j 1)
      let width : Fin N → ℂ := fun k => Real.sqrt (radialVar s (k : ℕ))
      let phase : Fin N → ℂ := fun k => Complex.exp (-Complex.I * ((k : ℕ) + 1 : ℂ) / (s : ℂ))
      connected width phase i j) atTop
      (𝓝 (dilog (Complex.exp (-2 * Complex.I / (s : ℂ))) / (2 * (s : ℂ) ^ 2))) := by
  exact NullConeRadial.checked_connected_limit hs
