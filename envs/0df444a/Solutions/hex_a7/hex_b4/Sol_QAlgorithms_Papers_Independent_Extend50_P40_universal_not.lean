-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P40.universal_not
-- status  : ACCEPTED   (prove)
-- author  : @Yivy Yu
-- created : 2026-12-09T02:16:40.682278+00:00
-- url     : https://prove2.me/submissions/1137064f-e1d2-4c01-8db9-70e6260e27d1

import Definitions.hex_71.hex_06.Def_QAlgorithms_Papers_Independent_Extend50_P40
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
noncomputable section
namespace QAlgorithms.Papers.Independent.Extend50.P40
open QAlgorithms
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Dependency50.P48 (pureFidelity)
namespace NOTProof
/-- Both nonzero amplitudes are multiples of one real square root. -/
theorem large_eq_twice_small : (Real.sqrt (2/3) : ℂ) = 2 * (Real.sqrt (1/6) : ℂ) := by
  have hr : Real.sqrt (2/3) = 2 * Real.sqrt (1/6) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  exact_mod_cast hr

theorem small_sq : (Real.sqrt (1/6) : ℂ) ^ 2 = (1/6 : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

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


/-- The machine marginal formula is valid even before normalizing the input. -/
theorem machine (psi : EuclideanSpace ℂ (Fin 2)) :
    marginalMachine (bhOutput psi) =
      (2/3 : ℂ) • pureDensity (orthogonalQubit psi) + (1/3 : ℂ) • pureDensity psi := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [marginalMachine, traceLeft, pureDensity, orthogonalQubit, bhOutput,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, bhMatrix, large_eq_twice_small,
      Complex.conj_ofNat, -Real.sqrt_div, -Real.sqrt_div', -Real.sqrt_inv, -one_div] <;>
    ring_nf <;> rw [small_sq] <;> norm_num <;> ring

theorem fidelity_machine (psi : EuclideanSpace ℂ (Fin 2)) (hpsi : ‖psi‖ = 1) :
    pureFidelity (orthogonalQubit psi) (marginalMachine (bhOutput psi)) = 2/3 := by
  rw [machine]
  have hn := qubit_normalization psi hpsi
  unfold pureFidelity effectProb
  have he : (pureDensity (orthogonalQubit psi) *
      ((2/3 : ℂ) • pureDensity (orthogonalQubit psi) + (1/3 : ℂ) • pureDensity psi)).trace = (2/3 : ℂ) := by
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, pureDensity, orthogonalQubit]
    linear_combination
      (2/3 * (psi 0 * conj (psi 0) + psi 1 * conj (psi 1) + 1)) * hn
  rw [he]
  norm_num


def tests (k : Fin 6) : EuclideanSpace ℂ (Fin 2) :=
  if k = 0 then ket 0 else if k = 1 then ket 1 else
  WithLp.toLp 2 ![(Real.sqrt (1/2) : ℂ),
    (Real.sqrt (1/2) : ℂ) * (if k = 2 then 1 else if k = 3 then -1 else if k = 4 then Complex.I else -Complex.I)]

theorem half_sq : (Real.sqrt (1/2) : ℂ)^2 = (1/2 : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem half_four : (Real.sqrt (1/2) : ℂ)^4 = (1/4 : ℂ) := by
  rw [show (4:ℕ) = 2*2 by rfl, pow_mul, half_sq]
  norm_num

theorem tests_norm (k : Fin 6) : ‖tests k‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  fin_cases k <;> norm_num [tests, ket, Fin.ext_iff, Complex.normSq_eq_norm_sq,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.sq_sqrt,
    -Real.sqrt_div, -Real.sqrt_div', -Real.sqrt_inv, -one_div]

/-- Six Pauli eigenstates form a degree-two spherical design. -/
theorem six_identity (E : Matrix (Fin 2) (Fin 2) ℂ) :
    (∑ k : Fin 6, (pureDensity (orthogonalQubit (tests k)) *
      (E * pureDensity (tests k) * Eᴴ)).trace) =
    2 * ((Eᴴ * E).trace) - E.trace * conj E.trace := by
  simp [Fin.sum_univ_six, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, pureDensity, orthogonalQubit, tests, ket,
    -Real.sqrt_div, -Real.sqrt_div', -Real.sqrt_inv, -one_div]
  ring_nf
  simp only [half_four, show Complex.I^4 = 1 by norm_num, Complex.I_sq]
  ring


theorem kraus_six {m : ℕ} (E : Fin m → Matrix (Fin 2) (Fin 2) ℂ)
    (hE : IsKrausFamily E) :
    (∑ k : Fin 6, pureFidelity (orthogonalQubit (tests k)) (krausApply E (pureDensity (tests k)))) ≤ 4 := by
  have hid :
      (∑ k : Fin 6, pureFidelity (orthogonalQubit (tests k)) (krausApply E (pureDensity (tests k)))) =
      4 - ∑ j, Complex.normSq (E j).trace := by
    simp only [pureFidelity, effectProb, krausApply, Matrix.mul_sum,
      Matrix.trace_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    simp_rw [← Complex.re_sum, six_identity]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Complex.mul_conj]
    rw [← Matrix.trace_sum, hE]
    simp [Complex.sub_re, Complex.mul_re, Complex.re_sum, Matrix.trace, Fin.sum_univ_two]
    norm_num
  rw [hid]
  have hnon : 0 ≤ ∑ j, Complex.normSq (E j).trace :=
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  linarith

theorem optimal (T : Superop (Fin 2) (Fin 2)) (f : ℝ) (hT : IsChannel T)
    (hf : ∀ psi : EuclideanSpace ℂ (Fin 2), ‖psi‖ = 1 →
      pureFidelity (orthogonalQubit psi) (T (pureDensity psi)) = f) : f ≤ 2/3 := by
  obtain ⟨m, E, hE, hTE⟩ := hT
  have h := kraus_six E hE
  have hk (k : Fin 6) : pureFidelity (orthogonalQubit (tests k))
      (krausApply E (pureDensity (tests k))) = f := by
    rw [← hTE]
    exact hf _ (tests_norm k)
  simp_rw [hk] at h
  norm_num at h
  linarith

theorem fidelity_self (psi : EuclideanSpace ℂ (Fin 2)) (hpsi : ‖psi‖ = 1) :
    pureFidelity (orthogonalQubit psi) (pureDensity (orthogonalQubit psi)) = 1 := by
  have hn := qubit_normalization psi hpsi
  unfold pureFidelity effectProb
  have he : (pureDensity (orthogonalQubit psi) * pureDensity (orthogonalQubit psi)).trace = (1 : ℂ) := by
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, pureDensity, orthogonalQubit]
    linear_combination (psi 0 * conj (psi 0) + psi 1 * conj (psi 1) + 1) * hn
  rw [he]
  norm_num

theorem impossible : ¬ ∃ T : Superop (Fin 2) (Fin 2), IsChannel T ∧
    ∀ psi : EuclideanSpace ℂ (Fin 2), ‖psi‖ = 1 →
      T (pureDensity psi) = pureDensity (orthogonalQubit psi) := by
  rintro ⟨T, hT, h⟩
  have hb := optimal T 1 hT (by intro psi hpsi; rw [h psi hpsi]; exact fidelity_self psi hpsi)
  norm_num at hb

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

def coefficient (A : Matrix (Fin 2) (Fin 2) ℂ) (p : Fin 3 × Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((-1/2 : ℂ) * (axis p.1 * A).trace) • axis p.2

theorem expansion (A : Matrix (Fin 2) (Fin 2) ℂ) (b : Fin 3 → ℝ) :
    (finBlochDensity b * A).trace • (1 - finBlochDensity b) +
      ((1 - finBlochDensity b) * A).trace • finBlochDensity b =
    (A.trace/2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ∑ p : Fin 3 × Fin 3, (b p.1 * b p.2) • coefficient A p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [finBlochDensity, QAlgorithms.Papers.Independent.Renew46.P24.blochDensity,
      QAlgorithms.Papers.Independent.Information100.P10.pauli,
      pauliX, pauliY, pauliZ, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three, Fin.sum_univ_two, coefficient, axis, Complex.real_smul,
      Complex.ofReal_mul] <;> ring

theorem measured_formula (A : Matrix (Fin 2) (Fin 2) ℂ) :
    measureNot A = (2/3 : ℂ) • (A.trace • 1) - (1/3 : ℂ) • A := by
  unfold measureNot
  simp_rw [expansion]
  rw [average_add _ _ continuous_const (by fun_prop), average_const, average_sum _ (by intro p; fun_prop)]
  simp_rw [quadratic_moment]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
  norm_num only [Fin.reduceFinMk, ↓reduceIte, add_zero, zero_add]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coefficient, axis, Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Complex.real_smul] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring



theorem third_sq : (Real.sqrt (1/3) : ℂ)^2 = (1/3 : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Three scaled Pauli matrices realize the anti-depolarizing channel on every operator. -/
theorem measured_channel : IsChannel measureNot := by
  let K : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun j => (Real.sqrt (1/3) : ℂ) • axis j
  refine ⟨3, K, ?_, ?_⟩
  · unfold IsKrausFamily
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K, axis, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_three, Fin.sum_univ_two,
        -Real.sqrt_div, -Real.sqrt_div', -Real.sqrt_inv, -one_div] <;>
      ring_nf <;> simp only [third_sq] <;> norm_num
  intro A
  rw [measured_formula]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [krausApply, K, axis, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_two,
      -Real.sqrt_div, -Real.sqrt_div', -Real.sqrt_inv, -one_div] <;>
    ring_nf <;> simp only [third_sq, Complex.I_sq] <;> ring

theorem measure_machine (psi : EuclideanSpace ℂ (Fin 2)) :
    measureNot (pureDensity psi) = marginalMachine (bhOutput psi) := by
  rw [measured_formula, machine]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pureDensity, orthogonalQubit, Matrix.trace, Fin.sum_univ_two] <;> ring

end NOTProof
end QAlgorithms.Papers.Independent.Extend50.P40

open QAlgorithms
open QAlgorithms.Papers.Independent.Extend50.P40
open QAlgorithms.Papers.Independent.Dependency50.P48 (pureFidelity)
open scoped Matrix ComplexConjugate
theorem solution :
    IsChannel measureNot ∧
    (∀ psi : EuclideanSpace ℂ (Fin 2), ‖psi‖ = 1 →
      measureNot (pureDensity psi) = marginalMachine (bhOutput psi)) ∧
    (∀ psi : EuclideanSpace ℂ (Fin 2), ‖psi‖ = 1 →
      marginalMachine (bhOutput psi) =
        (2 / 3 : ℂ) • pureDensity (orthogonalQubit psi) + (1 / 3 : ℂ) • pureDensity psi ∧
      pureFidelity (orthogonalQubit psi) (marginalMachine (bhOutput psi)) = 2 / 3) ∧
    (∀ (T : Superop (Fin 2) (Fin 2)) (f : ℝ), IsChannel T →
      (∀ psi : EuclideanSpace ℂ (Fin 2), ‖psi‖ = 1 → pureFidelity (orthogonalQubit psi) (T (pureDensity psi)) = f) → f ≤ 2 / 3) ∧
    (¬ ∃ T : Superop (Fin 2) (Fin 2), IsChannel T ∧
      ∀ psi : EuclideanSpace ℂ (Fin 2), ‖psi‖ = 1 → T (pureDensity psi) = pureDensity (orthogonalQubit psi)) := by
  refine ⟨NOTProof.measured_channel, ?_, ?_, NOTProof.optimal, NOTProof.impossible⟩
  · intro psi _
    exact NOTProof.measure_machine psi
  intro psi hpsi
  exact ⟨NOTProof.machine psi, NOTProof.fidelity_machine psi hpsi⟩
