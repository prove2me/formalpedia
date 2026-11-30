-- Prove2me | solution 1 for SYK.partitionFunction_swap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:03:38.211497+00:00
-- url     : https://prove2.me/submissions/fd7f35fa-627a-414c-944f-65402f3f1736

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Definitions.hex_67.hex_b4.Def_SYK_Model_Majorana
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
public import Theorems.hex_a4.hex_02.Thm_SYK_hamiltonian_swap
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
open SYK
namespace SYK
theorem _root_.solution {d : Type*} [Fintype d] [DecidableEq d]
    (P : Params) (M : MajoranaSystem P.N (Matrix d d ℂ))
    (i j : Fin P.N) (hij : i ≠ j) (β : ℝ) :
    ∃ c : InteractionIndex P.N P.q → ℝ,
      (∀ s, c s = 1 ∨ c s = -1) ∧
      ∀ J : InteractionIndex P.N P.q → ℝ,
        SYK.partitionFunction (β : ℂ)
          (hamiltonian P M
            (fun s => c s * J (MajoranaSystem.swapInteractionIndex i j s))) =
          SYK.partitionFunction (β : ℂ) (hamiltonian P M J) := by
  obtain ⟨c, hc, U, V, hUV, hVU, hH⟩ := hamiltonian_swap P M i j hij
  refine ⟨c, hc, ?_⟩
  intro J
  have hunit : IsUnit U := ⟨⟨U, V, hUV, hVU⟩, rfl⟩
  have hinv : U⁻¹ = V := Matrix.inv_eq_right_inv hUV
  simp only [SYK.partitionFunction, gibbsOperator]
  rw [hH J]
  have hconj : -(β : ℂ) • (U * hamiltonian P M J * V) =
      U * (-(β : ℂ) • hamiltonian P M J) * U⁻¹ := by
    rw [hinv, Matrix.mul_smul, Matrix.smul_mul]
  rw [hconj, Matrix.exp_conj _ _ hunit, hinv,
    Matrix.trace_mul_comm, ← mul_assoc, hVU, one_mul]
end SYK
