-- Prove2me | solution 1 for SYK.CLT.realPartitionFunction_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:04:14.666775+00:00
-- url     : https://prove2.me/submissions/d2fb198b-7d24-4c5c-b492-91c52a53c7f6

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
public import Theorems.hex_13.hex_d2.Thm_SYK_CLT_normalizedHamiltonian_trace_eq_zero
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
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
private theorem trace_exp_re_ge_card {A : Matrix d d ℂ}
    (hA : A.IsHermitian) (htr : Matrix.trace A = 0) :
    (Fintype.card d : ℝ) ≤ (Matrix.trace (NormedSpace.exp A)).re := by
  have hsum : (∑ i, hA.eigenvalues i) = 0 := by
    have ht := hA.trace_eq_sum_eigenvalues
    rw [htr] at ht
    have := congrArg Complex.re ht
    simpa using this.symm
  rw [trace_exp_eq_sum hA]
  simp only [Complex.re_sum, Complex.ofReal_re]
  calc
    (Fintype.card d : ℝ) = ∑ _i : d, (1 : ℝ) := by simp
    _ = ∑ i, (hA.eigenvalues i + 1) := by
      rw [Finset.sum_add_distrib, hsum]
      simp
    _ ≤ ∑ i, Real.exp (hA.eigenvalues i) := by
      apply Finset.sum_le_sum
      intro i _
      exact Real.add_one_le_exp _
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
    (M : MajoranaSystem P.N (Matrix d d ℂ)) (β : ℝ)
    (g : CouplingSpace P.N P.q) :
    1 ≤ realPartitionFunction P M β g := by
  let A : Matrix d d ℂ := (β : ℂ) • -normalizedHamiltonian P M g
  have hA : A.IsHermitian := by
    change star A = A
    simp [A, normalizedHamiltonian_self_adjoint]
  have htr : Matrix.trace A = 0 := by
    simp [A, normalizedHamiltonian_trace_eq_zero P M g]
  have h := trace_exp_re_ge_card hA htr
  have hd : (0 : ℝ) < Fintype.card d := Nat.cast_pos.mpr Fintype.card_pos
  have hdiv : 1 ≤ (Matrix.trace (NormedSpace.exp A)).re / (Fintype.card d : ℝ) :=
    (le_div_iff₀ hd).mpr (by simpa using h)
  simpa [realPartitionFunction, partitionFunction, normalizedTrace,
    gibbsOperator, A, Complex.div_natCast_re] using hdiv
end SYK.CLT
