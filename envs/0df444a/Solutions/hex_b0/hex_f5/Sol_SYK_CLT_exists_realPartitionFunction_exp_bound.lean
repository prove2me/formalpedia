-- Prove2me | solution 1 for SYK.CLT.exists_realPartitionFunction_exp_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:03:56.623209+00:00
-- url     : https://prove2.me/submissions/89668b9d-1494-4bc4-8f8d-7fc2a6ad8b8b

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_9d.hex_73.Thm_SYK_normalizedHamiltonian_self_adjoint
public import Theorems.hex_c4.hex_2e.Thm_SYK_normalizedHamiltonian_zero
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
public import Theorems.hex_5d.hex_7b.Thm_SYK_standardGaussianMeasure_eq_onEuclidean
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedHamiltonian_zero
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero
attribute [local simp] SYK.standardGaussianMeasure_eq_onEuclidean


attribute [local simp] SYK.CLT.partitionFunction_zero
attribute [local simp] SYK.CLT.realPartitionFunction_zero
attribute [local simp] SYK.CLT.realPartitionFunction_zero_coupling
section
public section
open MeasureTheory ProbabilityTheory
open scoped Topology NNReal Matrix.Norms.Operator
namespace SYK.CLT
section FiniteModel
variable {d : Type*} [Fintype d] [DecidableEq d]
private theorem trace_exp_eq_sum {A : Matrix d d ℂ} (hA : A.IsHermitian) :
    Matrix.trace (NormedSpace.exp A) =
      ∑ i, (Real.exp (hA.eigenvalues i) : ℂ) := by
  let U := hA.eigenvectorUnitary
  let D := Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hA.eigenvalues)
  have hAeq : A = (U : Matrix d d ℂ) * D * star (U : Matrix d d ℂ) := by
    simpa only [U, D, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hUinv : (U : Matrix d d ℂ)⁻¹ = star (U : Matrix d d ℂ) :=
    Matrix.inv_eq_right_inv (Unitary.coe_mul_star_self U)
  calc
    Matrix.trace (NormedSpace.exp A) =
        Matrix.trace (NormedSpace.exp ((U : Matrix d d ℂ) * D * (U : Matrix d d ℂ)⁻¹)) := by
          rw [hUinv, ← hAeq]
    _ = Matrix.trace ((U : Matrix d d ℂ) * NormedSpace.exp D * (U : Matrix d d ℂ)⁻¹) := by
          rw [Matrix.exp_conj _ _ Unitary.isUnit_coe]
    _ = Matrix.trace (NormedSpace.exp D) := by
          rw [hUinv, Matrix.trace_mul_comm, ← mul_assoc,
            Unitary.coe_star_mul_self, one_mul]
    _ = _ := by simp [D, Matrix.exp_diagonal, Matrix.trace_diagonal,
      ← Complex.exp_eq_exp_ℂ]
private theorem trace_exp_re_le_card_exp_norm {A : Matrix d d ℂ}
    (hA : A.IsHermitian) :
    (Matrix.trace (NormedSpace.exp A)).re ≤
      (Fintype.card d : ℝ) * Real.exp (‖A‖ * ‖(1 : Matrix d d ℂ)‖) := by
  rw [trace_exp_eq_sum hA]
  simp only [Complex.re_sum, Complex.ofReal_re]
  calc
    (∑ i, Real.exp (hA.eigenvalues i)) ≤
        ∑ _i : d, Real.exp (‖A‖ * ‖(1 : Matrix d d ℂ)‖) := by
      apply Finset.sum_le_sum
      intro i _
      apply Real.exp_le_exp.mpr
      have hmem := hA.eigenvalues_mem_spectrum_real i
      have hnorm := spectrum.norm_le_norm_mul_of_mem hmem
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hnorm)
    _ = (Fintype.card d : ℝ) * Real.exp (‖A‖ * ‖(1 : Matrix d d ℂ)‖) := by simp
end FiniteModel
end SYK.CLT
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open scoped Topology NNReal Matrix.Norms.Operator
open SYK SYK.CLT
variable {d : Type*} [Fintype d] [DecidableEq d]
namespace SYK.CLT
theorem _root_.solution [Nonempty d] (P : Params)
    (M : MajoranaSystem P.N (Matrix d d ℂ)) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : CouplingSpace P.N P.q,
      realPartitionFunction P M β g ≤ Real.exp (C * ‖g‖) := by
  obtain ⟨C, hC, hbound⟩ := (normalizedHamiltonianLinear P M).bound
  let K := |β| * C * ‖(1 : Matrix d d ℂ)‖
  refine ⟨K, by positivity, ?_⟩
  intro g
  let A : Matrix d d ℂ := (β : ℂ) • -normalizedHamiltonian P M g
  have hA : A.IsHermitian := by
    change star A = A
    simp [A, normalizedHamiltonian_self_adjoint]
  have h := trace_exp_re_le_card_exp_norm hA
  have hd : (0 : ℝ) < Fintype.card d := Nat.cast_pos.mpr Fintype.card_pos
  have hZ : realPartitionFunction P M β g ≤
      Real.exp (‖A‖ * ‖(1 : Matrix d d ℂ)‖) := by
    have hdiv : (Matrix.trace (NormedSpace.exp A)).re / (Fintype.card d : ℝ) ≤
        Real.exp (‖A‖ * ‖(1 : Matrix d d ℂ)‖) := by
      apply (div_le_iff₀ hd).mpr
      simpa [mul_comm] using h
    simpa [realPartitionFunction, partitionFunction, normalizedTrace,
      gibbsOperator, A, Complex.div_natCast_re] using hdiv
  apply hZ.trans (Real.exp_le_exp.mpr ?_)
  have hlinear : ‖normalizedHamiltonian P M g‖ ≤ C * ‖g‖ := by
    convert hbound g using 1
    rfl
  calc
    ‖A‖ * ‖(1 : Matrix d d ℂ)‖ =
        |β| * ‖normalizedHamiltonian P M g‖ * ‖(1 : Matrix d d ℂ)‖ := by
          simp [A, norm_smul]
    _ ≤ |β| * (C * ‖g‖) * ‖(1 : Matrix d d ℂ)‖ := by gcongr
    _ = K * ‖g‖ := by ring
end SYK.CLT
