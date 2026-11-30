-- Prove2me | solution 1 for LIDT.MIPStarRE.LDT.Commutativity.leftRightTensor_prefix_pointMeasurement_normalization
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-27T13:50:29.722978+00:00
-- url     : https://prove2.me/submissions/f8b8f4a2-f169-4ba1-8607-d94e03cf819d

-- Generated proof for MIPStarRE.LDT.Commutativity.leftRightTensor_prefix_pointMeasurement_normalization.
import Definitions.hex_34.hex_ec.Def_LIDT_MIPStarRE_LDT_Basic_AxisParallelLine
import Definitions.hex_2e.hex_d7.Def_LIDT_MIPStarRE_LDT_Basic_DiagonalLine
import Definitions.hex_b8.hex_85.Def_LIDT_MIPStarRE_LDT_Basic_Distribution
import Definitions.hex_20.hex_c0.Def_LIDT_MIPStarRE_LDT_Basic_DistributionAvg
import Definitions.hex_6a.hex_59.Def_LIDT_MIPStarRE_LDT_Basic_DistributionUniformSums
import Definitions.hex_b0.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_LinePolynomials
import Definitions.hex_3e.hex_8c.Def_LIDT_MIPStarRE_LDT_Basic_LowDegreePolynomial
import Definitions.hex_1c.hex_cc.Def_LIDT_MIPStarRE_LDT_Basic_MeasurementLift
import Definitions.hex_17.hex_1a.Def_LIDT_MIPStarRE_LDT_Basic_OpFamily
import Definitions.hex_eb.hex_96.Def_LIDT_MIPStarRE_LDT_Basic_OperatorExpectations
import Definitions.hex_0a.hex_11.Def_LIDT_MIPStarRE_LDT_Basic_PMFAverages
import Definitions.hex_9b.hex_cc.Def_LIDT_MIPStarRE_LDT_Basic_PMFUniformAverages
import Definitions.hex_a3.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_ParametersBase
import Definitions.hex_15.hex_b4.Def_LIDT_MIPStarRE_LDT_Basic_ParametersFiniteAnswers
import Definitions.hex_54.hex_25.Def_LIDT_MIPStarRE_LDT_Basic_QuantumState
import Definitions.hex_ea.hex_1a.Def_LIDT_MIPStarRE_LDT_Basic_SubMeasurementCore
import Definitions.hex_ed.hex_07.Def_LIDT_MIPStarRE_LDT_Basic_SubMeasurementFamilies
import Definitions.hex_d1.hex_86.Def_LIDT_MIPStarRE_LDT_Basic_TensorPlacement
import Definitions.hex_b4.hex_4e.Def_LIDT_MIPStarRE_LDT_CommutativityPoints_Defs
import Definitions.hex_69.hex_59.Def_LIDT_MIPStarRE_LDT_Commutativity_Defs_Core
import Definitions.hex_49.hex_44.Def_LIDT_MIPStarRE_LDT_Commutativity_Defs_Normalization
import Definitions.hex_c3.hex_27.Def_LIDT_MIPStarRE_LDT_Commutativity_Defs_Stability
import Definitions.hex_0a.hex_2c.Def_LIDT_MIPStarRE_LDT_Commutativity_Scaffold_Core
import Definitions.hex_57.hex_f3.Def_LIDT_MIPStarRE_LDT_Commutativity_Scaffold_Products
import Definitions.hex_73.hex_c7.Def_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Defs_Core
import Definitions.hex_a4.hex_6f.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Defs_Core
import Definitions.hex_ff.hex_c2.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Defs
import Definitions.hex_42.hex_ac.Def_LIDT_MIPStarRE_LDT_Preliminaries_ComparisonCore
import Definitions.hex_17.hex_74.Def_LIDT_MIPStarRE_LDT_Preliminaries_Defs
import Definitions.hex_bd.hex_d1.Def_LIDT_MIPStarRE_LDT_Preliminaries_DistanceBounds
import Definitions.hex_ad.hex_e7.Def_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichPrep_Core
import Definitions.hex_37.hex_a2.Def_LIDT_MIPStarRE_LDT_Tactic_QuantumNonneg
import Definitions.hex_cc.hex_12.Def_LIDT_MIPStarRE_LDT_Test_Defs
import Definitions.hex_8a.hex_1f.Def_LIDT_MIPStarRE_LDT_Test_StrategyCore
import Definitions.hex_5d.hex_4e.Def_LIDT_MIPStarRE_LDT_Test_StrategyPolynomialFamilies
import Definitions.hex_f9.hex_2d.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_Basic
import Definitions.hex_a0.hex_ba.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_BlockDiagonal
import Definitions.hex_11.hex_64.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_NormalizedTrace
import Definitions.hex_0f.hex_41.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_Order
import Definitions.hex_39.hex_05.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_TracePairing
import Definitions.hex_c1.hex_e3.Def_LIDT_MIPStarRE_Quantum_Measurement
import Mathlib
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProbabilityMassFunction.Monad

open scoped _root_.Matrix

namespace LIDT.MIPStarRE.LDT.Commutativity
end LIDT.MIPStarRE.LDT.Commutativity
namespace LIDT.MIPStarRE.LDT.Preliminaries
end LIDT.MIPStarRE.LDT.Preliminaries

namespace LIDT

end LIDT

open LIDT
/-!
# Tensor normalization helpers for the evaluated-slice paper chain

This file contains the normalization estimates used as side conditions for
`closenessOfIP` and its adjoint form in the scalar approximation chain.
-/

@[expose] public section

open LIDT.MIPStarRE.LDT.Commutativity

open MIPStarRE.LDT
open MIPStarRE.LDT.ExpansionHypercubeGraph
open MIPStarRE.LDT.CommutativityPoints
open scoped BigOperators MatrixOrder _root_.Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem solution
    {α β : Type*} [Fintype α] [Fintype β]
    (A : _root_.LIDT.MIPStarRE.LDT.SubMeas α ι) (B : _root_.LIDT.MIPStarRE.LDT.SubMeas β ι) (R : _root_.LIDT.MIPStarRE.LDT.ProjMeas β ι) :
    ∑ a : α,
        (∑ b : β,
          _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (A.outcome a * B.outcome b) *
            _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (R.outcome b)) *
        (∑ b : β,
          _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (A.outcome a * B.outcome b) *
            _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (R.outcome b))ᴴ ≤
      (1 : _root_.LIDT.MIPStarRE.Quantum.Op (ι × ι)) := by
  classical
  let D : α → _root_.LIDT.MIPStarRE.Quantum.Op (ι × ι) := fun a =>
    ∑ b : β,
      _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (A.outcome a * B.outcome b) *
        _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (R.outcome b)
  have hrow_le : ∀ a : α, D a * (D a)ᴴ ≤ _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (A.outcome a) := by
    intro a
    have hrow_expand :
        D a * (D a)ᴴ =
          ∑ b : β,
            _root_.LIDT.MIPStarRE.LDT.opTensor (A.outcome a * (B.outcome b * (B.outcome b * A.outcome a)))
              (R.outcome b) := by
      unfold D
      calc
        (∑ b : β,
            _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (A.outcome a * B.outcome b) *
              _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (R.outcome b)) *
            (∑ b : β,
              _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (A.outcome a * B.outcome b) *
                _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (R.outcome b))ᴴ
          = (∑ b : β,
            _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (A.outcome a * B.outcome b) *
              _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (R.outcome b)) *
              (∑ c : β,
                (_root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (A.outcome a * B.outcome c) *
                  _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (R.outcome c))ᴴ) := by
                rw [Matrix.conjTranspose_sum]
        _ = ∑ b : β, ∑ c : β,
              (_root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (A.outcome a * B.outcome b) *
                _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (R.outcome b)) *
              (_root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (A.outcome a * B.outcome c) *
                _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (R.outcome c))ᴴ := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl ?_
                intro b _
                rw [Finset.mul_sum]
        _ = ∑ b : β,
              (_root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (A.outcome a * B.outcome b) *
                _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (R.outcome b)) *
              (_root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (A.outcome a * B.outcome b) *
                _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (R.outcome b))ᴴ := by
                refine Finset.sum_congr rfl ?_
                intro b _
                rw [Finset.sum_eq_single b]
                · intro c _ hcb
                  have hbc : b ≠ c := fun h => hcb h.symm
                  have horth : R.outcome b * R.outcome c = 0 := R.outcome_orthogonal b c hbc
                  calc
                    (_root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (A.outcome a * B.outcome b) *
                        _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (R.outcome b)) *
                        (_root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (A.outcome a * B.outcome c) *
                          _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (R.outcome c))ᴴ
                      = _root_.LIDT.MIPStarRE.LDT.opTensor (A.outcome a * B.outcome b) (R.outcome b) *
                          (_root_.LIDT.MIPStarRE.LDT.opTensor (A.outcome a * B.outcome c) (R.outcome c))ᴴ := by
                          rw [_root_.LIDT.MIPStarRE.LDT.leftTensor_mul_rightTensor_eq_opTensor,
                            _root_.LIDT.MIPStarRE.LDT.leftTensor_mul_rightTensor_eq_opTensor]
                    _ = _root_.LIDT.MIPStarRE.LDT.opTensor (A.outcome a * B.outcome b) (R.outcome b) *
                          _root_.LIDT.MIPStarRE.LDT.opTensor ((A.outcome a * B.outcome c)ᴴ) ((R.outcome c)ᴴ) := by
                          rw [_root_.LIDT.MIPStarRE.LDT.conjTranspose_opTensor]
                    _ = _root_.LIDT.MIPStarRE.LDT.opTensor ((A.outcome a * B.outcome b) *
                            ((A.outcome a * B.outcome c)ᴴ))
                          (R.outcome b * (R.outcome c)ᴴ) := by
                          rw [_root_.LIDT.MIPStarRE.LDT.opTensor_mul]
                    _ = 0 := by
                          have hRherm : (R.outcome c)ᴴ = R.outcome c :=
                            R.outcome_hermitian c
                          rw [hRherm, horth]
                          simp [_root_.LIDT.MIPStarRE.LDT.opTensor]
                · simp
        _ = ∑ b : β,
            _root_.LIDT.MIPStarRE.LDT.opTensor (A.outcome a * (B.outcome b * (B.outcome b * A.outcome a)))
              (R.outcome b) := by
                refine Finset.sum_congr rfl ?_
                intro b _
                calc
                  (_root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (A.outcome a * B.outcome b) *
                        _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (R.outcome b)) *
                      (_root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (A.outcome a * B.outcome b) *
                        _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (R.outcome b))ᴴ
                    = _root_.LIDT.MIPStarRE.LDT.opTensor (A.outcome a * B.outcome b) (R.outcome b) *
                        (_root_.LIDT.MIPStarRE.LDT.opTensor (A.outcome a * B.outcome b) (R.outcome b))ᴴ := by
                        rw [_root_.LIDT.MIPStarRE.LDT.leftTensor_mul_rightTensor_eq_opTensor]
                  _ = _root_.LIDT.MIPStarRE.LDT.opTensor (A.outcome a * B.outcome b) (R.outcome b) *
                        _root_.LIDT.MIPStarRE.LDT.opTensor ((A.outcome a * B.outcome b)ᴴ) ((R.outcome b)ᴴ) := by
                        rw [_root_.LIDT.MIPStarRE.LDT.conjTranspose_opTensor]
                  _ = _root_.LIDT.MIPStarRE.LDT.opTensor ((A.outcome a * B.outcome b) *
                          ((A.outcome a * B.outcome b)ᴴ))
                        (R.outcome b * (R.outcome b)ᴴ) := by
                        rw [_root_.LIDT.MIPStarRE.LDT.opTensor_mul]
                  _ = _root_.LIDT.MIPStarRE.LDT.opTensor (A.outcome a * (B.outcome b * (B.outcome b * A.outcome a)))
                        (R.outcome b) := by
                        have hABadj : (A.outcome a * B.outcome b)ᴴ =
                            B.outcome b * A.outcome a := by
                          rw [Matrix.conjTranspose_mul, A.outcome_hermitian a,
                            B.outcome_hermitian b]
                        have hRherm : (R.outcome b)ᴴ = R.outcome b :=
                          R.outcome_hermitian b
                        rw [hABadj, hRherm, R.proj b]
                        congr 1
                        noncomm_ring
    have hbound_terms :
        (∑ b : β,
            _root_.LIDT.MIPStarRE.LDT.opTensor (A.outcome a * (B.outcome b * (B.outcome b * A.outcome a)))
              (R.outcome b)) ≤
          ∑ b : β, _root_.LIDT.MIPStarRE.LDT.opTensor (A.outcome a) (R.outcome b) := by
      refine Finset.sum_le_sum ?_
      intro b _
      apply _root_.LIDT.MIPStarRE.LDT.opTensor_mono_left
      · have hBsq : B.outcome b * B.outcome b ≤ B.outcome b :=
          _root_.LIDT.MIPStarRE.Quantum.sq_le_self (B.outcome_pos b) (B.outcome_le_one b)
        have hleft1 :
            A.outcome a * (B.outcome b * B.outcome b) * A.outcome a ≤
              A.outcome a * B.outcome b * A.outcome a := by
          exact IsSelfAdjoint.conjugate_le_conjugate hBsq (A.outcome_hermitian a)
        have hleft2 :
            A.outcome a * B.outcome b * A.outcome a ≤
              A.outcome a * (1 : _root_.LIDT.MIPStarRE.Quantum.Op ι) * A.outcome a := by
          exact IsSelfAdjoint.conjugate_le_conjugate (B.outcome_le_one b) (A.outcome_hermitian a)
        have hleft3 :
            A.outcome a * (1 : _root_.LIDT.MIPStarRE.Quantum.Op ι) * A.outcome a ≤
              A.outcome a := by
          simpa using _root_.LIDT.MIPStarRE.Quantum.sq_le_self (A.outcome_pos a) (A.outcome_le_one a)
        calc
          A.outcome a * (B.outcome b * (B.outcome b * A.outcome a))
              = A.outcome a * (B.outcome b * B.outcome b) * A.outcome a := by
                noncomm_ring
          _ ≤ A.outcome a * B.outcome b * A.outcome a := hleft1
          _ ≤ A.outcome a * (1 : _root_.LIDT.MIPStarRE.Quantum.Op ι) * A.outcome a := hleft2
          _ ≤ A.outcome a := hleft3
      · exact R.outcome_pos b
    have hsum_right :
        (∑ b : β, _root_.LIDT.MIPStarRE.LDT.opTensor (A.outcome a) (R.outcome b)) =
          _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (A.outcome a) := by
      calc
        (∑ b : β, _root_.LIDT.MIPStarRE.LDT.opTensor (A.outcome a) (R.outcome b))
            = ∑ b : β,
                _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (A.outcome a) *
                  _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (R.outcome b) := by
              simp [_root_.LIDT.MIPStarRE.LDT.leftTensor_mul_rightTensor_eq_opTensor]
        _ = _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (A.outcome a) *
              (∑ b : β, _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (R.outcome b)) := by
              rw [← Matrix.mul_sum]
        _ = _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (A.outcome a) *
              _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (∑ b : β, R.outcome b) := by
              rw [_root_.LIDT.MIPStarRE.LDT.rightTensor_finset_sum]
        _ = _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (A.outcome a) := by
              rw [R.sum_eq, _root_.LIDT.MIPStarRE.LDT.rightTensor_one]
              simp
    calc
      D a * (D a)ᴴ
          = ∑ b : β,
            _root_.LIDT.MIPStarRE.LDT.opTensor (A.outcome a * (B.outcome b * (B.outcome b * A.outcome a)))
              (R.outcome b) := hrow_expand
      _ ≤ ∑ b : β, _root_.LIDT.MIPStarRE.LDT.opTensor (A.outcome a) (R.outcome b) := hbound_terms
      _ = _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (A.outcome a) := hsum_right
  calc
    ∑ a : α,
        (∑ b : β,
          _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (A.outcome a * B.outcome b) *
            _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (R.outcome b)) *
        (∑ b : β,
          _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (A.outcome a * B.outcome b) *
            _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (R.outcome b))ᴴ
      = ∑ a : α, D a * (D a)ᴴ := by rfl
    _ ≤ ∑ a : α, _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (A.outcome a) := by
          exact Finset.sum_le_sum fun a _ => hrow_le a
    _ = _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) A.total := by
          rw [_root_.LIDT.MIPStarRE.LDT.leftTensor_finset_sum, A.sum_eq_total]
    _ ≤ 1 := _root_.LIDT.MIPStarRE.LDT.leftTensor_le_one (ι₂ := ι) A.total_le_one
