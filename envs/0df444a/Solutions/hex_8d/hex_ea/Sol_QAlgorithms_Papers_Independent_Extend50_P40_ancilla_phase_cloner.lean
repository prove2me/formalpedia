-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P40.ancilla_phase_cloner
-- status  : ACCEPTED   (prove)
-- author  : @Yivy Yu
-- created : 2026-12-15T02:14:01.919384+00:00
-- url     : https://prove2.me/submissions/29c4b31e-aafe-4990-8707-3ec9fe81fdca

import Definitions.hex_71.hex_06.Def_QAlgorithms_Papers_Independent_Extend50_P40
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
noncomputable section
namespace QAlgorithms.Papers.Independent.Extend50.P40
open QAlgorithms
open scoped Matrix ComplexConjugate ComplexOrder BigOperators
open QAlgorithms.Papers.Independent.Dependency50.P12 (sigma)
open QAlgorithms.Papers.Independent.Dependency50.P48 (pureFidelity)
open QAlgorithms.Papers.Independent.Information100.P22 (bell)
open QAlgorithms.Papers.Independent.Support21.P16 (oneMixed)
namespace PhaseProof
abbrev QMat := Matrix (Fin 2) (Fin 2) ℂ

/-- Complete the two specified rotation columns in each machine sector. -/
def rotation (theta : ℝ) : Matrix (Triple 2) (Triple 2) ℂ := fun p q =>
  if p=q then if q.1=q.2.1 then 1 else (Real.cos theta:ℂ)
  else if p=(q.2.1,(q.1,q.2.2)) then
    if q.1=q.2.2 then -(Real.sin theta:ℂ) else (Real.sin theta:ℂ)
  else 0

theorem rotation_isometry (theta : ℝ) : (rotation theta)ᴴ * rotation theta=1 := by
  have ht := Real.cos_sq_add_sin_sq theta
  ext ⟨i,j,k⟩ ⟨l,m,n⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> fin_cases m <;> fin_cases n <;>
    apply Complex.ext <;>
    norm_num [rotation, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, -Complex.ofReal_cos, -Complex.ofReal_sin]
    <;> nlinarith [ht]

theorem columns (theta : ℝ) :
    WithLp.toLp 2 ((rotation theta).mulVec (ket (0,(0,0)))) = ket (0,(0,0)) ∧
    WithLp.toLp 2 ((rotation theta).mulVec (ket (1,(1,1)))) = ket (1,(1,1)) ∧
    WithLp.toLp 2 ((rotation theta).mulVec (ket (1,(0,0)))) =
      (Real.cos theta:ℂ) • ket (1,(0,0)) + (Real.sin theta:ℂ) • ket (0,(1,0)) ∧
    WithLp.toLp 2 ((rotation theta).mulVec (ket (0,(1,1)))) =
      (Real.cos theta:ℂ) • ket (0,(1,1)) + (Real.sin theta:ℂ) • ket (1,(0,1)) := by
  refine ⟨?_,?_,?_,?_⟩ <;> ext ⟨i,j,k⟩ <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [rotation, ket, Matrix.mulVec, dotProduct,
      Fin.ext_iff, -Fin.val_eq_zero_iff]

theorem rotation_action (theta : ℝ) (psi : EuclideanSpace ℂ (Fin 2)) :
    WithLp.toLp 2 ((rotation theta).mulVec (tensorVec psi (bell (Fin 2)))) = phaseOutput theta psi := by
  ext ⟨i,j,k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [rotation, phaseOutput, phaseClonerMatrix, tensorVec, bell, Matrix.mulVec,
      dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.ext_iff, -Fin.val_eq_zero_iff,
      -Real.sqrt_div, -Real.sqrt_div', -Real.sqrt_inv, -one_div] <;> ring

theorem root_coefficient (theta : ℝ) (h0 : 0≤theta) (h1 : theta≤Real.pi/2) :
    Real.sqrt (((1+Real.cos theta)/2)*(1-(1+Real.cos theta)/2))=Real.sin theta/2 := by
  have hs : 0≤Real.sin theta :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  rw [show ((1+Real.cos theta)/2)*(1-(1+Real.cos theta)/2)=(Real.sin theta/2)^2 by
    nlinarith [Real.cos_sq_add_sin_sq theta]]
  exact Real.sqrt_sq (by positivity)

theorem cerf_action (theta : ℝ) (h0 : 0≤theta) (h1 : theta≤Real.pi/2)
    (psi : EuclideanSpace ℂ (Fin 2)) :
    WithLp.toLp 2 ((phaseCerf theta).mulVec (tensorVec psi (bell (Fin 2)))) = phaseOutput theta psi := by
  have hs := root_coefficient theta h0 h1
  ext ⟨i,j,k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [phaseCerf, onFirstTwo, hs, sigma, QAlgorithms.QubitChannels.sigma,
      pauliX, pauliY, pauliZ, phaseOutput, phaseClonerMatrix, tensorVec, bell,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply,
      Fin.ext_iff, -Fin.val_eq_zero_iff, -Real.sqrt_div, -Real.sqrt_div',
      -Real.sqrt_inv, -one_div, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring

def rho (theta : ℝ) : QMat :=
  !![(1/2:ℂ), (Real.cos theta : ℂ)/2 - (Real.sin theta : ℂ)*Complex.I/2;
     (Real.cos theta : ℂ)/2 + (Real.sin theta : ℂ)*Complex.I/2, (1/2:ℂ)]

theorem equator_density (theta : ℝ) : pureDensity (equator theta)=rho theta := by
  have hs : ((Real.sqrt 2 : ℂ)⁻¹)^2=(1/2:ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have he : Complex.exp (Complex.I*(theta:ℂ))=(Real.cos theta:ℂ)+(Real.sin theta:ℂ)*Complex.I := by
    rw [mul_comm, Complex.exp_ofReal_mul_I]
  have hn : (Real.cos theta:ℂ)^2+(Real.sin theta:ℂ)^2=1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq theta
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [equator, pureDensity, rho, he, div_eq_mul_inv,
      -Real.sqrt_div, -Real.sqrt_div', -Real.sqrt_inv, -one_div,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
  all_goals ring_nf
  all_goals simp only [hs, Complex.I_sq]
  all_goals ring_nf
  all_goals linear_combination (1/2:ℂ)*hn


/-- The six nonzero amplitudes on an equatorial input, with the machine retained. -/
def state (theta a : ℝ) : EuclideanSpace ℂ (Triple 2) := WithLp.toLp 2 fun p =>
  let z : ℂ := (Real.cos a:ℂ)+(Real.sin a:ℂ)*Complex.I
  if p=(0,(0,0)) then (1/2:ℂ)
  else if p=(0,(1,1)) then (Real.cos theta:ℂ)/2
  else if p=(1,(0,1)) then (Real.sin theta:ℂ)/2
  else if p=(1,(0,0)) then z*(Real.cos theta:ℂ)/2
  else if p=(0,(1,0)) then z*(Real.sin theta:ℂ)/2
  else if p=(1,(1,1)) then z/2 else 0

theorem equator_output (theta a : ℝ) : phaseOutput theta (equator a)=state theta a := by
  have hs : ((Real.sqrt 2:ℂ)⁻¹)^2=(1/2:ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have he : Complex.exp (Complex.I*(a:ℂ))=(Real.cos a:ℂ)+(Real.sin a:ℂ)*Complex.I := by
    rw [mul_comm, Complex.exp_ofReal_mul_I]
  ext ⟨i,j,k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [phaseOutput, phaseClonerMatrix, equator, state, he, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.ext_iff, -Fin.val_eq_zero_iff, div_eq_mul_inv,
      -Real.sqrt_div, -Real.sqrt_div', -Real.sqrt_inv, -one_div,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
  all_goals ring_nf
  all_goals simp only [hs]
  all_goals ring

theorem marginals (theta a : ℝ) :
    cloneMarginalA (phaseOutput theta (equator a)) = depol (Real.cos theta) (pureDensity (equator a)) ∧
    cloneMarginalB (phaseOutput theta (equator a)) = depol (Real.sin theta) (pureDensity (equator a)) := by
  have ht := Real.cos_sq_add_sin_sq theta
  have ha := Real.cos_sq_add_sin_sq a
  rw [equator_output, equator_density]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [cloneMarginalA, cloneMarginalB, state, pureDensity, traceRight, traceLeft,
      depol, oneMixed, rho, Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im, map_ofNat, -Complex.ofReal_cos, -Complex.ofReal_sin]
  all_goals first
    | solve | ring
    | solve | linear_combination (1/4:ℝ)*ht + (Real.sin theta^2/4)*ha
    | solve | linear_combination (1/4:ℝ)*ht + ((1+Real.cos theta^2)/4)*ha
    | solve | linear_combination (1/4:ℝ)*ht + (Real.cos theta^2/4)*ha
    | solve | linear_combination (1/4:ℝ)*ht + ((1+Real.sin theta^2)/4)*ha

theorem radial_fidelity (eta a : ℝ) :
    pureFidelity (equator a) (depol eta (pureDensity (equator a)))=(1+eta)/2 := by
  unfold pureFidelity effectProb
  rw [equator_density]
  have ha := Real.cos_sq_add_sin_sq a
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  simp [rho, depol, oneMixed, Matrix.trace, Fin.sum_univ_two,
    Complex.mul_re, Complex.mul_im, -Complex.ofReal_cos, -Complex.ofReal_sin]
  linear_combination (eta/2)*ha

theorem fidelities (theta a : ℝ) :
    pureFidelity (equator a) (cloneMarginalA (phaseOutput theta (equator a)))=(1+Real.cos theta)/2 ∧
    pureFidelity (equator a) (cloneMarginalB (phaseOutput theta (equator a)))=(1+Real.sin theta)/2 := by
  rw [(marginals theta a).1, (marginals theta a).2, radial_fidelity, radial_fidelity]
  exact ⟨rfl,rfl⟩

end PhaseProof
end QAlgorithms.Papers.Independent.Extend50.P40

noncomputable section

open QAlgorithms.Papers.Independent.Extend50.P40

open QAlgorithms

open scoped Matrix ComplexOrder ComplexConjugate BigOperators Topology

open MeasureTheory Filter

open scoped Matrix.Norms.Frobenius

open QAlgorithms.Papers.Independent.Dependency50.P12 (sigma)

open QAlgorithms.Papers.Independent.Dependency50.P48 (pureFidelity)

attribute [local instance] Classical.propDecidable Classical.decEq

open QAlgorithms.Papers.Independent.Support21.P16
  (CloneMap IsBoseInputChannel coherentTensor tensorWithIdentity canonicalCloner
   HasBoseOutput HasBlackCowCoefficient canonicalCoefficient oneMixed)

open QAlgorithms.Papers.Independent.Renew46.P45
  (TensorMat boseProjector siteObservable)

open QAlgorithms.Papers.Independent.Information100.P58 (Word)

/-- II.D.3, PDF p.12 Eqs.(41)–(42): four specified columns admit a unitary
extension; the ancilla construction has the same equatorial fidelities. -/
theorem solution (theta : ℝ) (h0 : 0 ≤ theta) (h1 : theta ≤ Real.pi / 2) :
    ∃ U : Matrix.unitaryGroup (Triple 2) ℂ,
      WithLp.toLp 2 ((U : Matrix (Triple 2) (Triple 2) ℂ).mulVec (ket (0, (0, 0)))) = ket (0, (0, 0)) ∧
      WithLp.toLp 2 ((U : Matrix (Triple 2) (Triple 2) ℂ).mulVec (ket (1, (1, 1)))) = ket (1, (1, 1)) ∧
      WithLp.toLp 2 ((U : Matrix (Triple 2) (Triple 2) ℂ).mulVec (ket (1, (0, 0)))) =
        (Real.cos theta : ℂ) • ket (1, (0, 0)) + (Real.sin theta : ℂ) • ket (0, (1, 0)) ∧
      WithLp.toLp 2 ((U : Matrix (Triple 2) (Triple 2) ℂ).mulVec (ket (0, (1, 1)))) =
        (Real.cos theta : ℂ) • ket (0, (1, 1)) + (Real.sin theta : ℂ) • ket (1, (0, 1)) ∧
      (∀ psi : EuclideanSpace ℂ (Fin 2),
        WithLp.toLp 2 ((U : Matrix (Triple 2) (Triple 2) ℂ).mulVec (tensorVec psi (QAlgorithms.Papers.Independent.Information100.P22.bell (Fin 2)))) = phaseOutput theta psi) ∧
      (∀ psi : EuclideanSpace ℂ (Fin 2), WithLp.toLp 2 ((phaseCerf theta).mulVec (tensorVec psi (QAlgorithms.Papers.Independent.Information100.P22.bell (Fin 2)))) = phaseOutput theta psi) ∧
      (∀ a : ℝ, pureFidelity (equator a) (cloneMarginalA (phaseOutput theta (equator a))) = (1 + Real.cos theta) / 2 ∧
        pureFidelity (equator a) (cloneMarginalB (phaseOutput theta (equator a))) = (1 + Real.sin theta) / 2)  := by
  let U : Matrix.unitaryGroup (Triple 2) ℂ :=
    ⟨PhaseProof.rotation theta, Matrix.mem_unitaryGroup_iff'.mpr (PhaseProof.rotation_isometry theta)⟩
  have hc := PhaseProof.columns theta
  exact ⟨U, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
    PhaseProof.rotation_action theta, PhaseProof.cerf_action theta h0 h1, PhaseProof.fidelities theta⟩



end

