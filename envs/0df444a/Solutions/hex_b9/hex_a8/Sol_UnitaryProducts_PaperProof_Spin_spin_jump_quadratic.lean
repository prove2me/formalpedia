-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.spin_jump_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:42:44.724451+00:00
-- url     : https://prove2.me/submissions/374cd60b-cd80-4211-9489-dd93dad32ed6

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_3e.hex_84.Thm_UnitaryProducts_PaperProof_Spin_family_derivative
public import Theorems.hex_9f.hex_32.Thm_UnitaryProducts_PaperProof_Spin_family_derivative_lipschitz
public import Theorems.hex_a4.hex_27.Thm_UnitaryProducts_PaperProof_Spin_familySlope_supNorm
public import Theorems.hex_bc.hex_43.Thm_UnitaryProducts_PaperProof_Spin_family_width
public import Theorems.hex_ef.hex_17.Thm_UnitaryProducts_PaperProof_hamiltonian_jump_sum_integral
public import Theorems.hex_c4.hex_7d.Thm_UnitaryProducts_PaperProof_paperClockJump_sum_eq
public import Theorems.hex_af.hex_2d.Thm_UnitaryProducts_Paper_paperFrameMult_deriv_eq_series
public import Theorems.hex_b0.hex_23.Thm_UnitaryProducts_Paper_paperFrameMult_eq_series
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory Asymptotics
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution {ω w : ℝ} (hω : 0 ≤ ω) (hωw : ω ≤ w)
    (hw : w < 2 * π) (θ : ℝ) {T : ℕ} (hT : 0 < T) :
    (∑ j ∈ Finset.Icc 1 T, ‖paperClockJump (family ω θ) (familySlope ω θ) T j‖) ≤
      (1 / T : ℝ) *
        (Corrector.frameMult w * ω / 2 +
          (2 * deriv Corrector.frameMult w) * ω ^ 2 / 4) * θ ^ 2 := by
  have hj := hamiltonian_jump_sum_integral hT (family ω θ) (familySlope ω θ)
    (fun s _ ↦ family_hermitian ω θ s)
    (fun s _ ↦ (family_derivative ω θ s).hasDerivWithinAt)
    (fun s _ t _ ↦ family_derivative_lipschitz hω θ s t) hw
    (fun j _ i k ↦ (family_width hω θ (j / T) i k).trans hωw)
  have hw0 : 0 ≤ w := hω.trans hωw
  rw [paperClockJump_sum_eq (family ω θ) (familySlope ω θ)
    (fun s _ ↦ family_hermitian ω θ s) hw
    (fun j _ i k ↦ (family_width hω θ (j / T) i k).trans hωw),
    paperFrameMult_eq_series hw0 hw, paperFrameMult_deriv_eq_series hw0 hw]
  rw [familySlope_supNorm hω] at hj
  convert hj using 1
  simp only [div_pow, mul_pow, sq_abs]
  ring
end UnitaryProducts.PaperProof.Spin
