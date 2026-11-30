-- Prove2me | solution 1 for SYK.partitionFunction_sign_gauge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:04:08.912789+00:00
-- url     : https://prove2.me/submissions/5a48c427-f0c2-4b9b-9bbc-ea778bd1397c

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Definitions.hex_67.hex_b4.Def_SYK_Model_Majorana
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
public import Theorems.hex_0f.hex_a7.Thm_SYK_hamiltonian_gauge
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
theorem _root_.solution {n : Type*} [Fintype n] [DecidableEq n]
    (P : Params) (hN : Even P.N) (M : MajoranaSystem P.N (Matrix n n ℂ)) (β : ℝ)
    (J : InteractionIndex P.N P.q → ℝ) (s : Fin P.N → ℝ) (hs : ∀ x, s x = 1 ∨ s x = -1) :
    SYK.partitionFunction (β : ℂ) (hamiltonian P M J) =
      SYK.partitionFunction (β : ℂ)
        (hamiltonian P M (fun I => signCharacter s I * J I)) := by
  obtain ⟨U, V, hUV, hVU, hH⟩ := hamiltonian_gauge P hN M J s hs
  have hunit : IsUnit U := ⟨⟨U, V, hUV, hVU⟩, rfl⟩
  have hinv : U⁻¹ = V := Matrix.inv_eq_right_inv hUV
  simp only [SYK.partitionFunction, gibbsOperator]
  rw [hH]
  have : -(β : ℂ) • (U * hamiltonian P M J * V) = U * (-(β : ℂ) • hamiltonian P M J) * U⁻¹ := by
    rw [hinv, Matrix.mul_smul, Matrix.smul_mul]
  rw [this, Matrix.exp_conj _ _ hunit, hinv, Matrix.trace_mul_comm, ← mul_assoc, hVU, one_mul]
end SYK
