-- Prove2me | solution 1 for QEC.Coding.Why24AppendixANF.evaluate_sourcePhasePolynomial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T06:00:36.403606+00:00
-- url     : https://prove2.me/submissions/f5c089e0-ca1c-4f02-ab4f-bf80910662ae

import Definitions.hex_51.hex_6c.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Field
import Definitions.hex_8c.hex_a7.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Evaluation
import Theorems.hex_92.hex_7d.Thm_QEC_Coding_Why24AppendixANF_polynomialEval_evaluate_linearANFWord
import Theorems.hex_a2.hex_11.Thm_QEC_Coding_Why24AppendixANF_selectedCoordinates_symm_eq_sum
import Theorems.hex_97.hex_2a.Thm_QEC_Coding_Why24AppendixANF_polynomialEval_evaluate_selectedSquareANFWord
import Theorems.hex_d9.hex_74.Thm_QEC_Coding_Why24AppendixANF_polynomialEval_evaluate_selectedFourthANFWord
import Theorems.hex_3e.hex_f5.Thm_QEC_Coding_Why24AppendixANF_traceTensor_eq_trace
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_f3.hex_ee.Thm_QEC_Coding_Why24AppendixANF_polynomialEval_selectedBasisFourthWord
import Theorems.hex_83.hex_31.Thm_QEC_Coding_Why24AppendixANF_polynomialEval_selectedBasisSquareWord
import Theorems.hex_7e.hex_c7.Thm_QEC_Coding_Why24BooleanANF_evaluate_generator
import Theorems.hex_c2.hex_38.Thm_QEC_Coding_Why24BooleanANF_generator_mul_self
import Theorems.hex_cf.hex_59.Thm_QEC_Coding_why24QuditZ_apply
import Theorems.hex_b1.hex_35.Thm_QEC_Coding_why24U_apply
import Theorems.hex_15.hex_1b.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_apply
import Theorems.hex_66.hex_69.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_toOperator
import Theorems.hex_7c.hex_8d.Thm_QEC_Semantics_OperatorMatrix_matrixUnit_apply
import Theorems.hex_9b.hex_1a.Thm_QEC_Semantics_QuantumChannel_comp_apply
import Theorems.hex_e5.hex_80.Thm_QEC_Semantics_QuantumChannel_id_apply
import Theorems.hex_55.hex_bb.Thm_QEC_Semantics_Qubit_localXSupport_apply
import Theorems.hex_b3.hex_00.Thm_QEC_Semantics_Qubit_localZSupport_apply
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Coding.Why24BooleanANF.evaluate_generator
attribute [local simp] QEC.Coding.Why24BooleanANF.generator_mul_self
attribute [local simp] QEC.Coding.why24QuditZ_apply
attribute [local simp] QEC.Coding.why24U_apply
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_apply
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_toOperator
attribute [local simp] QEC.Semantics.OperatorMatrix.matrixUnit_apply
attribute [local simp] QEC.Semantics.QuantumChannel.comp_apply
attribute [local simp] QEC.Semantics.QuantumChannel.id_apply
attribute [local simp] QEC.Semantics.Qubit.localXSupport_apply
attribute [local simp] QEC.Semantics.Qubit.localZSupport_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator


section
noncomputable section
namespace QEC.Coding.Why24AppendixANF
open scoped BigOperators
open Why24BooleanANF
private theorem trace_selected_triple_sums (word : Word) :
    Algebra.trace (ZMod 2) F1024
        ((∑ first : Fin 10,
            word first • f1024SelectedSelfDualBasis first) *
          (∑ second : Fin 10,
            word second • f1024SelectedSelfDualBasis second ^ 2) *
          (∑ third : Fin 10,
            word third • f1024SelectedSelfDualBasis third ^ 4)) =
      ∑ first : Fin 10, ∑ second : Fin 10, ∑ third : Fin 10,
        (word first * word second * word third) *
          Algebra.trace (ZMod 2) F1024
            (f1024SelectedSelfDualBasis first *
              f1024SelectedSelfDualBasis second ^ 2 *
              f1024SelectedSelfDualBasis third ^ 4) := by
  rw [Fintype.sum_mul_sum]
  simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro first _
  apply Finset.sum_congr rfl
  intro second _
  apply Finset.sum_congr rfl
  intro third _
  have hterm :
      (word first • f1024SelectedSelfDualBasis first) *
          (word second • f1024SelectedSelfDualBasis second ^ 2) *
          (word third • f1024SelectedSelfDualBasis third ^ 4) =
        (word first * word second * word third) •
          (f1024SelectedSelfDualBasis first *
            f1024SelectedSelfDualBasis second ^ 2 *
            f1024SelectedSelfDualBasis third ^ 4) := by
    simp only [Algebra.smul_def, map_mul]
    ring
  rw [hterm, (Algebra.trace (ZMod 2) F1024).map_smul]
  simp only [smul_eq_mul]
end QEC.Coding.Why24AppendixANF
end
end

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
open scoped BigOperators
open Why24BooleanANF
namespace QEC.Coding.Why24AppendixANF
theorem _root_.solution (word : Word) :
    evaluate word sourcePhasePolynomial =
      Algebra.trace (ZMod 2) F1024
        ((f1024SelectedCoordinates.symm word) ^ 7) := by
  have hevaluate :
      evaluate word sourcePhasePolynomial =
        ∑ first : Fin 10, ∑ second : Fin 10, ∑ third : Fin 10,
          (word first * word second * word third) *
            Algebra.trace (ZMod 2) F1024
              (f1024SelectedSelfDualBasis first *
                f1024SelectedSelfDualBasis second ^ 2 *
                f1024SelectedSelfDualBasis third ^ 4) := by
    rw [sourcePhasePolynomial, map_sum]
    apply Finset.sum_congr rfl
    intro first _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro second _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro third _
    simp only [map_smul, map_mul, evaluate_generator, smul_eq_mul]
    rw [traceTensor_eq_trace]
    ring
  rw [hevaluate, ← trace_selected_triple_sums,
    ← selectedCoordinates_symm_eq_sum]
  have hsquare := polynomialEval_evaluate_selectedSquareANFWord word
  have hfourth := polynomialEval_evaluate_selectedFourthANFWord word
  rw [selectedSquareANFWord, polynomialEval_evaluate_linearANFWord] at hsquare
  rw [selectedFourthANFWord, polynomialEval_evaluate_linearANFWord] at hfourth
  simp_rw [polynomialEval_selectedBasisSquareWord] at hsquare
  simp_rw [polynomialEval_selectedBasisFourthWord] at hfourth
  rw [hsquare, hfourth]
  congr 1
  ring
end QEC.Coding.Why24AppendixANF
