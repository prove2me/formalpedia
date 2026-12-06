-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P85.residue_ringHom
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:09:57.468025+00:00
-- url     : https://prove2.me/submissions/e4e5fa03-b4ce-44a5-bf8f-867569d62a6f

import Definitions.hex_d2.hex_ff.Def_QAlgorithms_Papers_Independent_Intakethird100_P85
noncomputable section

namespace OmegaResidueProof

open QAlgorithms.Papers.Independent.Gap48.P10

open scoped Classical BigOperators

local notation "ω" => QAlgorithms.gateT true true

lemma s2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma s2mul : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)

lemma lin_sqrt (x y : ℤ) (h : (x : ℝ) + (y : ℝ) * Real.sqrt 2 = 0) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst hy
    simp at h
    exact ⟨by exact_mod_cast h, rfl⟩
  · exfalso
    have hy' : (y : ℝ) ≠ 0 := by exact_mod_cast hy
    have : Real.sqrt 2 = ((-x / y : ℚ) : ℝ) := by
      push_cast; field_simp; linarith
    exact irrational_sqrt_two ⟨_, this.symm⟩

lemma omega_eq : Complex.exp (Complex.I * Real.pi / 4) =
    ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ := by
  have : Complex.I * Real.pi / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  apply Complex.ext <;> simp

lemma om_eq : QAlgorithms.gateT true true = ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ := by
  simp [QAlgorithms.gateT, omega_eq]

lemma ocv_re (a : Fin 4 → ℤ) :
    (omegaCoordinatesValue a).re = a 3 + (a 2 - a 0) * (Real.sqrt 2 / 2) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := s2sq
  simp [omegaCoordinatesValue, om_eq, pow_succ, Complex.mul_re, Complex.mul_im]
  have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, h2]
  ring_nf; rw [h3]; try rw [h2]
  ring

lemma ocv_im (a : Fin 4 → ℤ) :
    (omegaCoordinatesValue a).im = a 1 + (a 0 + a 2) * (Real.sqrt 2 / 2) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := s2sq
  simp [omegaCoordinatesValue, om_eq, pow_succ, Complex.mul_re, Complex.mul_im]
  have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, h2]
  ring_nf; rw [h3]; try rw [h2]
  ring

lemma ocv_inj (a b : Fin 4 → ℤ) (h : omegaCoordinatesValue a = omegaCoordinatesValue b) : a = b := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  rw [ocv_re, ocv_re] at hr
  rw [ocv_im, ocv_im] at hi
  obtain ⟨r1, r2⟩ := lin_sqrt (2 * (a 3 - b 3)) ((a 2 - a 0) - (b 2 - b 0)) (by push_cast; linarith)
  obtain ⟨i1, i2⟩ := lin_sqrt (2 * (a 1 - b 1)) ((a 0 + a 2) - (b 0 + b 2)) (by push_cast; linarith)
  funext j
  fin_cases j <;> simp <;> omega

lemma coords_eq (a : Fin 4 → ℤ) : omegaCoordinates (omegaCoordinatesValue a) = a := by
  have h : InZomega (omegaCoordinatesValue a) := ⟨a, rfl⟩
  unfold omegaCoordinates
  rw [dif_pos h]
  exact ocv_inj _ _ (Classical.choose_spec h)

lemma residue_eq (a : Fin 4 → ℤ) : residue (omegaCoordinatesValue a) = fun j => (a j : ZMod 2) := by
  funext j; simp [residue, coords_eq]

lemma om2 : (ω) ^ 2 = Complex.I := by
  rw [om_eq]; apply Complex.ext <;> simp [pow_two, s2mul] <;> ring_nf <;> rw [s2sq] <;> norm_num

lemma om4 : (ω) ^ 4 = -1 := by
  rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, om2, Complex.I_sq]

def mulc (a b : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0,
    a 1 * b 3 + a 2 * b 2 + a 3 * b 1 - a 0 * b 0,
    a 2 * b 3 + a 3 * b 2 - a 0 * b 1 - a 1 * b 0,
    a 3 * b 3 - a 0 * b 2 - a 1 * b 1 - a 2 * b 0]

lemma ocv_add (a b : Fin 4 → ℤ) :
    omegaCoordinatesValue a + omegaCoordinatesValue b = omegaCoordinatesValue (a + b) := by
  simp [omegaCoordinatesValue]; ring

lemma ocv_mul (a b : Fin 4 → ℤ) :
    omegaCoordinatesValue a * omegaCoordinatesValue b = omegaCoordinatesValue (mulc a b) := by
  simp only [omegaCoordinatesValue, mulc]
  simp
  linear_combination ((a 0 : ℂ) * b 0 * (ω) ^ 2 + ((a 0 : ℂ) * b 1 + a 1 * b 0) * (ω) +
    ((a 0 : ℂ) * b 2 + a 1 * b 1 + a 2 * b 0)) * om4

lemma ocv_zero : omegaCoordinatesValue 0 = 0 := by simp [omegaCoordinatesValue]

lemma ocv_one : omegaCoordinatesValue ![0, 0, 0, 1] = 1 := by simp [omegaCoordinatesValue]

lemma res_add {x y : ℂ} (hx : InZomega x) (hy : InZomega y) :
    residue (x + y) = residue x + residue y := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
  rw [ocv_add, residue_eq, residue_eq, residue_eq]; funext j; simp

lemma res_mul {x y : ℂ} (hx : InZomega x) (hy : InZomega y) :
    residue (x * y) = residueMultiply (residue x) (residue y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
  rw [ocv_mul, residue_eq, residue_eq, residue_eq]
  funext l
  fin_cases l <;> simp [residueMultiply, Fin.sum_univ_four, mulc, CharTwo.neg_eq, CharTwo.sub_eq_add] <;> ring

lemma res_zero : residue 0 = 0 := by
  rw [← ocv_zero, residue_eq]; funext j; simp

lemma res_one : residue 1 = bits 1 := by
  rw [← ocv_one, residue_eq]; funext j; fin_cases j <;> rfl

end OmegaResidueProof

end

open OmegaResidueProof
noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P85

open scoped Classical BigOperators

open QAlgorithms

open QAlgorithms.Papers.Independent.Gap48.P10
  (InZomega InDomega Residue bits residue residueMultiply Reducible)

open QAlgorithms.Papers.Independent.Support21.P13
  (synthesisRing integralRing coordinateValue HTLetter htWordMatrix EntriesInRing cliffordTLibrary)

local notation "omega" => QAlgorithms.gateT true true

local notation "sqrtTwo" => ((Real.sqrt 2 : ℝ) : ℂ)

/-- Remark 5, PDF p.2: rho is a surjective ring homomorphism with quotient multiplication. -/
theorem _root_.solution :
    residue 0 = bits 0 ∧ residue 1 = bits 1 ∧
    (∀ t s : ℂ, InZomega t → InZomega s → residue (t + s) = residue t + residue s) ∧
    (∀ t s : ℂ, InZomega t → InZomega s →
      residue (t * s) = residueMultiply (residue t) (residue s)) ∧
    (∀ x : Residue, ∃ t : ℂ, InZomega t ∧ residue t = x) := by
  refine ⟨?_, res_one, fun _ _ ht hs => res_add ht hs, fun _ _ ht hs => res_mul ht hs, ?_⟩
  · rw [res_zero]
    funext j
    fin_cases j <;> rfl
  · intro x
    let a : Fin 4 → ℤ := fun j => ((x j).val : ℤ)
    refine ⟨QAlgorithms.Papers.Independent.Gap48.P10.omegaCoordinatesValue a, ⟨a,rfl⟩, ?_⟩
    rw [residue_eq]
    funext j
    simp [a,ZMod.natCast_zmod_val]

end QAlgorithms.Papers.Independent.Intakethird100.P85

end
