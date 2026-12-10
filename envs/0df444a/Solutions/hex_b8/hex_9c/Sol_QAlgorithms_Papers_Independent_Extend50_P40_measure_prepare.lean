-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P40.measure_prepare
-- status  : ACCEPTED   (prove)
-- author  : @Yivy Yu
-- created : 2026-12-10T02:05:12.511387+00:00
-- url     : https://prove2.me/submissions/bfd03a3e-c72d-41d9-b1b9-6053e6134a6c

import Definitions.hex_71.hex_06.Def_QAlgorithms_Papers_Independent_Extend50_P40
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000
noncomputable section
namespace QAlgorithms.Papers.Independent.Extend50.P40
open QAlgorithms MeasureTheory
open scoped Matrix ComplexConjugate Matrix.Norms.Frobenius
open QAlgorithms.Papers.Independent.Dependency50.P48 (pureFidelity)
open QAlgorithms.Papers.Independent.Support21.P16 (oneMixed)
namespace MeasureProof
-- Spherical quadratic integration lemmas reused from the accepted universal-NOT proof.
def point (a z : ℝ) : Fin 3 → ℝ :=
  ![Real.sqrt (1-z^2)*Real.cos a, Real.sqrt (1-z^2)*Real.sin a, z]

def angle (i j : Fin 3) (a : ℝ) : ℝ :=
  if i = 0 then (if j = 0 then Real.cos a^2 else if j = 1 then Real.cos a*Real.sin a else Real.cos a)
  else if i = 1 then (if j = 0 then Real.cos a*Real.sin a else if j = 1 then Real.sin a^2 else Real.sin a)
  else (if j = 0 then Real.cos a else if j = 1 then Real.sin a else 1)

def height (i j : Fin 3) (z : ℝ) : ℝ :=
  if i = 2 then (if j = 2 then z^2 else Real.sqrt (1-z^2)*z)
  else if j = 2 then Real.sqrt (1-z^2)*z else Real.sqrt (1-z^2)^2

theorem factor (i j : Fin 3) (a z : ℝ) : point a z i * point a z j = angle i j a * height i j z := by
  fin_cases i <;> fin_cases j <;> simp [point, angle, height, Fin.ext_iff] <;> ring

theorem rectangular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f g : ℝ → ℝ) (C : E) :
    (1/(4*Real.pi) : ℝ) • (∫ a in (0:ℝ)..2*Real.pi, ∫ z in (-1:ℝ)..1, (f a*g z) • C) =
      (((∫ a in (0:ℝ)..2*Real.pi, f a) * (∫ z in (-1:ℝ)..1, g z))/(4*Real.pi)) • C := by
  simp_rw [mul_smul, intervalIntegral.integral_smul, intervalIntegral.integral_smul_const,
    smul_smul]
  congr 1
  ring

theorem angular (i j : Fin 3) :
    (∫ a in (0:ℝ)..2*Real.pi, angle i j a) =
      if i = j then (if i = 2 then 2*Real.pi else Real.pi) else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [angle, Fin.ext_iff, integral_cos_sq, integral_sin_sq, integral_sin,
      integral_cos, show (fun a : ℝ => Real.cos a * Real.sin a) = (fun a => Real.sin a*Real.cos a) by funext a; ring,
      integral_sin_mul_cos₁, Real.sin_two_pi, Real.cos_two_pi]

theorem vertical_sq : (∫ z in (-1:ℝ)..1, Real.sqrt (1-z^2)^2) = 4/3 := by
  have h : (∫ z in (-1:ℝ)..1, Real.sqrt (1-z^2)^2) = ∫ z in (-1:ℝ)..1, (1-z^2) := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [Set.uIcc_of_le (by norm_num)] at hz
    apply Real.sq_sqrt
    nlinarith [hz.1, hz.2]
  rw [h, intervalIntegral.integral_sub (f := fun z : ℝ => 1) (g := fun z : ℝ => z^2) (continuous_const.intervalIntegrable _ _) ((continuous_id.pow 2).intervalIntegrable _ _)]
  norm_num [integral_pow]

theorem quadratic_moment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (i j : Fin 3) (C : E) :
    sphereAverage (fun b => (b i*b j) • C) = if i = j then (1/3:ℝ) • C else 0 := by
  unfold sphereAverage
  change (1/(4*Real.pi):ℝ) • (∫ a in (0:ℝ)..2*Real.pi, ∫ z in (-1:ℝ)..1, (point a z i*point a z j) • C) = _
  simp_rw [factor]
  rw [rectangular, angular]
  fin_cases i <;> fin_cases j <;>
    simp [height, Fin.ext_iff, vertical_sq, integral_pow] <;>
    (congr 1; field_simp <;> ring)


theorem point_cont : Continuous (fun p : ℝ × ℝ => point p.1 p.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [point] <;> fun_prop

theorem average_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f g : (Fin 3 → ℝ) → E) (hf : Continuous f) (hg : Continuous g) :
    sphereAverage (fun b => f b + g b) = sphereAverage f + sphereAverage g := by
  have hfi (a : ℝ) : Continuous (fun z => f (point a z)) := hf.comp (by unfold point; fun_prop)
  have hgi (a : ℝ) : Continuous (fun z => g (point a z)) := hg.comp (by unfold point; fun_prop)
  have hfo : Continuous (fun a => ∫ z in (-1:ℝ)..1, f (point a z)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun a z => f (point a z)) (hf.comp point_cont) _ _
  have hgo : Continuous (fun a => ∫ z in (-1:ℝ)..1, g (point a z)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun a z => g (point a z)) (hg.comp point_cont) _ _
  unfold sphereAverage
  change (1/(4*Real.pi):ℝ) • (∫ a in (0:ℝ)..2*Real.pi, ∫ z in (-1:ℝ)..1, f (point a z)+g (point a z)) = _
  simp_rw [intervalIntegral.integral_add ((hfi _).intervalIntegrable _ _) ((hgi _).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_add (hfo.intervalIntegrable _ _) (hgo.intervalIntegrable _ _), smul_add]
  rfl

theorem average_sum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ι → (Fin 3 → ℝ) → E) (hf : ∀ i, Continuous (f i)) :
    sphereAverage (fun b => ∑ i, f i b) = ∑ i, sphereAverage (f i) := by
  have hfi (i : ι) (a : ℝ) : Continuous (fun z => f i (point a z)) :=
    (hf i).comp (by unfold point; fun_prop)
  have hfo (i : ι) : Continuous (fun a => ∫ z in (-1:ℝ)..1, f i (point a z)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun a z => f i (point a z)) ((hf i).comp point_cont) _ _
  unfold sphereAverage
  change (1/(4*Real.pi):ℝ) • (∫ a in (0:ℝ)..2*Real.pi, ∫ z in (-1:ℝ)..1, ∑ i, f i (point a z)) = _
  simp_rw [intervalIntegral.integral_finsetSum (fun i _ => (hfi i _).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hfo i).intervalIntegrable _ _), Finset.smul_sum]
  rfl

theorem average_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (C : E) : sphereAverage (fun _ => C) = C := by
  simp only [sphereAverage, intervalIntegral.integral_const, smul_smul]
  convert one_smul ℝ C using 1
  congr 1
  field_simp [Real.pi_ne_zero]
  ring


open QAlgorithms
open scoped Matrix.Norms.Frobenius


def axis (k : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0,1;1,0], !![0,-Complex.I;Complex.I,0], !![1,0;0,-1]] k

def coefficient (A : Matrix (Fin 2) (Fin 2) ℂ) (p : Fin 3 × Fin 3) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (A.trace/4) • Matrix.kronecker (axis p.1) (axis p.2) +
    ((axis p.1 * A).trace/4) •
      (Matrix.kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) (axis p.2) + Matrix.kronecker (axis p.2) 1)

/-- Pairing opposite measurement outcomes cancels every odd Bloch monomial. -/
theorem expansion (A : Matrix (Fin 2) (Fin 2) ℂ) (b : Fin 3 → ℝ) :
    (finBlochDensity b * A).trace • Matrix.kronecker (finBlochDensity b) (finBlochDensity b) +
      ((1 - finBlochDensity b) * A).trace • Matrix.kronecker (1-finBlochDensity b) (1-finBlochDensity b) =
    (A.trace/4) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
      ∑ p : Fin 3 × Fin 3, (b p.1 * b p.2) • coefficient A p := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [finBlochDensity, QAlgorithms.Papers.Independent.Renew46.P24.blochDensity,
      QAlgorithms.Papers.Independent.Information100.P10.pauli,
      pauliX, pauliY, pauliZ, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three, Fin.sum_univ_two, coefficient, axis, Complex.real_smul,
      Complex.ofReal_mul] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

def flat (p : Fin 2 × Fin 2) : Fin 4 := ⟨2*p.1.val+p.2.val, by omega⟩

def output (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (!![A 0 0/2+A 1 1/6, A 0 1/6, A 0 1/6, 0;
      A 1 0/6, (A 0 0+A 1 1)/6, (A 0 0+A 1 1)/6, A 0 1/6;
      A 1 0/6, (A 0 0+A 1 1)/6, (A 0 0+A 1 1)/6, A 0 1/6;
      0, A 1 0/6, A 1 0/6, A 0 0/6+A 1 1/2] : Matrix (Fin 4) (Fin 4) ℂ).submatrix flat flat

theorem averaged_formula (A : Matrix (Fin 2) (Fin 2) ℂ) : randomBasisCloner A = output A := by
  unfold randomBasisCloner
  simp_rw [expansion]
  rw [average_add _ _ continuous_const (by fun_prop), average_const, average_sum _ (by intro p; fun_prop)]
  simp_rw [quadratic_moment]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
  norm_num only [Fin.reduceFinMk, ↓reduceIte, add_zero, zero_add]
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [coefficient, axis, Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Complex.real_smul, output, flat, Fin.reduceFinMk] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring


def phase (k : Fin 6) : ℂ := if k = 2 then 1 else if k = 3 then -1 else if k = 4 then Complex.I else -Complex.I

def kraus (k : Fin 6) : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ := fun p i =>
  if k = 0 then (Real.sqrt (1/3) : ℂ) * (if p.1 = 0 ∧ p.2 = 0 ∧ i = 0 then 1 else 0)
  else if k = 1 then (Real.sqrt (1/3) : ℂ) * (if p.1 = 1 ∧ p.2 = 1 ∧ i = 1 then 1 else 0)
  else (Real.sqrt (1/24) : ℂ) * (if p.1 = 0 then 1 else phase k) *
    (if p.2 = 0 then 1 else phase k) * conj (if i = 0 then 1 else phase k)

theorem third_sq : (Real.sqrt (1/3) : ℂ)^2 = (1/3 : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem twentyfourth_sq : (Real.sqrt (1/24) : ℂ)^2 = (1/24 : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem I_six : Complex.I^6 = -1 := by
  rw [show (6:ℕ) = 2*3 by rfl, pow_mul, Complex.I_sq]
  norm_num

theorem kraus_normalized : IsKrausFamily kraus := by
  unfold IsKrausFamily
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kraus, phase, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_six, Fin.sum_univ_two, Fin.ext_iff, -Fin.val_eq_zero_iff,
      -Real.sqrt_div, -Real.sqrt_div', -Real.sqrt_inv, -one_div] <;>
    ring_nf <;> simp only [third_sq, twentyfourth_sq, Complex.I_sq,
      show Complex.I^4 = 1 by norm_num, I_six] <;> norm_num

theorem kraus_action (A : Matrix (Fin 2) (Fin 2) ℂ) : krausApply kraus A = output A := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [krausApply, kraus, phase, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_six, Fin.sum_univ_two, Fin.ext_iff, -Fin.val_eq_zero_iff, output, flat, Fin.reduceFinMk,
      -Real.sqrt_div, -Real.sqrt_div', -Real.sqrt_inv, -one_div] <;>
    ring_nf <;> simp only [third_sq, twentyfourth_sq, Complex.I_sq,
      show Complex.I^4 = 1 by norm_num, I_six] <;> ring

theorem cloner_channel : IsChannel randomBasisCloner := by
  refine ⟨6, kraus, kraus_normalized, ?_⟩
  intro A
  exact (averaged_formula A).trans (kraus_action A).symm


theorem marginals (A : Matrix (Fin 2) (Fin 2) ℂ) :
    traceRight (randomBasisCloner A) = depol (1/3) A ∧
    traceLeft (randomBasisCloner A) = depol (1/3) A := by
  rw [averaged_formula]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [traceRight, traceLeft, output, flat, Fin.reduceFinMk, Fin.sum_univ_two,
      depol, oneMixed, Matrix.trace] <;> ring

/-- A normalized qubit's two probabilities sum to one in complex coordinates. -/
theorem qubit_normalization (psi : EuclideanSpace ℂ (Fin 2)) (hpsi : ‖psi‖ = 1) :
    psi 0 * conj (psi 0) + psi 1 * conj (psi 1) = 1 := by
  have hn : ‖psi 0‖ ^ 2 + ‖psi 1‖ ^ 2 = 1 := by
    have hn := congrArg (fun r : ℝ => r^2) hpsi
    change ‖psi‖ ^ 2 = (1:ℝ)^2 at hn
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
    simpa only [one_pow] using hn
  rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add]
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hn]
  rfl

/-- Fidelity of the actual depolarized pure input. -/
theorem fidelity (psi : EuclideanSpace ℂ (Fin 2)) (hpsi : ‖psi‖ = 1) :
    pureFidelity psi (depol (1/3) (pureDensity psi)) = 2/3 := by
  have hn := qubit_normalization psi hpsi
  unfold pureFidelity effectProb
  have he : (pureDensity psi * depol (1/3) (pureDensity psi)).trace = (2/3 : ℂ) := by
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, pureDensity,
      depol, oneMixed]
    linear_combination
      (2/3 * (psi 0 * conj (psi 0) + psi 1 * conj (psi 1) + 1)) * hn
  rw [he]
  norm_num


end MeasureProof
end QAlgorithms.Papers.Independent.Extend50.P40

open QAlgorithms
open QAlgorithms.Papers.Independent.Extend50.P40
open QAlgorithms.Papers.Independent.Dependency50.P48 (pureFidelity)
theorem solution :
    IsChannel randomBasisCloner ∧ ∀ psi : EuclideanSpace ℂ (Fin 2), ‖psi‖ = 1 →
      pureFidelity psi (traceRight (randomBasisCloner (pureDensity psi))) = 2 / 3 ∧
      pureFidelity psi (traceLeft (randomBasisCloner (pureDensity psi))) = 2 / 3 := by
  refine ⟨MeasureProof.cloner_channel, ?_⟩
  intro psi hpsi
  rw [(MeasureProof.marginals (pureDensity psi)).1, (MeasureProof.marginals (pureDensity psi)).2]
  exact ⟨MeasureProof.fidelity psi hpsi, MeasureProof.fidelity psi hpsi⟩
