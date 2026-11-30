-- Prove2me | solution 1 for MIPStarRE.QPBT.WinImplications.msConsConsistency_eq_mismatch
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-28T02:37:31.900322+00:00
-- url     : https://prove2.me/submissions/6f7810c1-8284-476e-91f3-f1aa5f70d071

-- Generated proof for MIPStarRE.QPBT.WinImplications.msConsConsistency_eq_mismatch.
import Definitions.hex_34.hex_ec.Def_LIDT_MIPStarRE_LDT_Basic_AxisParallelLine
import Definitions.hex_2e.hex_d7.Def_LIDT_MIPStarRE_LDT_Basic_DiagonalLine
import Definitions.hex_b8.hex_85.Def_LIDT_MIPStarRE_LDT_Basic_Distribution
import Definitions.hex_b0.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_LinePolynomials
import Definitions.hex_3e.hex_8c.Def_LIDT_MIPStarRE_LDT_Basic_LowDegreePolynomial
import Definitions.hex_17.hex_1a.Def_LIDT_MIPStarRE_LDT_Basic_OpFamily
import Definitions.hex_a3.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_ParametersBase
import Definitions.hex_15.hex_b4.Def_LIDT_MIPStarRE_LDT_Basic_ParametersFiniteAnswers
import Definitions.hex_54.hex_25.Def_LIDT_MIPStarRE_LDT_Basic_QuantumState
import Definitions.hex_b4.hex_4e.Def_LIDT_MIPStarRE_LDT_CommutativityPoints_Defs
import Definitions.hex_73.hex_c7.Def_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Defs_Core
import Definitions.hex_a4.hex_6f.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Defs_Core
import Definitions.hex_ff.hex_c2.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Defs
import Definitions.hex_d2.hex_59.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Families
import Definitions.hex_15.hex_1b.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Interpolation
import Definitions.hex_42.hex_fd.Def_LIDT_MIPStarRE_LDT_Tactic_AvgCongr
import Definitions.hex_8a.hex_1f.Def_LIDT_MIPStarRE_LDT_Test_StrategyCore
import Definitions.hex_f9.hex_2d.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_Basic
import Definitions.hex_c1.hex_e3.Def_LIDT_MIPStarRE_Quantum_Measurement
import Definitions.hex_60.hex_a0.Def_QPBT_QPBT_Algebra_FieldBasis
import Definitions.hex_90.hex_d1.Def_QPBT_QPBT_Algebra_Pauli
import Definitions.hex_13.hex_79.Def_QPBT_QPBT_Games_Consistency
import Definitions.hex_7c.hex_cf.Def_QPBT_QPBT_Games_Defs
import Definitions.hex_e4.hex_20.Def_QPBT_QPBT_Observables_Anticommuting
import Definitions.hex_f4.hex_84.Def_QPBT_QPBT_Observables_Defs
import Definitions.hex_db.hex_fc.Def_QPBT_QPBT_Observables_WinImplications_Commuting
import Definitions.hex_31.hex_f1.Def_QPBT_QPBT_Observables_WinImplications_MagicSquare
import Definitions.hex_ad.hex_af.Def_QPBT_QPBT_Observables_WinImplications_Setup
import Definitions.hex_bc.hex_62.Def_QPBT_QPBT_Test_MagicSquare
import Definitions.hex_16.hex_4a.Def_QPBT_QPBT_Test_PauliBasisTest
import Mathlib
import Theorems.hex_e7.hex_8e.Thm_LIDT_MIPStarRE_Quantum_Measurement_postprocess_comp
import Theorems.hex_96.hex_41.Thm_MIPStarRE_QPBT_WinImplications_consistencyDefect_postprocess_eq_mismatch
import Theorems.hex_c4.hex_25.Thm_MIPStarRE_QPBT_consistencyDefect_congr

namespace LIDT.MIPStarRE.LDT
end LIDT.MIPStarRE.LDT
namespace LIDT.MIPStarRE.Quantum
end LIDT.MIPStarRE.Quantum
namespace MIPStarRE.QPBT
end MIPStarRE.QPBT
namespace MIPStarRE.QPBT.WinImplications
end MIPStarRE.QPBT.WinImplications

/-!
# Magic Square winning implications

This module proves the exact induced Magic Square value and variable
consistency bounds on anticommuting Pauli tuples.

## References

The Magic Square value and consistency theorems prove items 6 and 7
of `lem:qld-win-implications`
from `references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:192-267`
and blueprint `lem:qld-win-implications` and `lem:qld-win-implications-obs`.
-/



open scoped BigOperators Matrix ComplexOrder

open MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT hiding Measurement
open LIDT.MIPStarRE.Quantum



open MIPStarRE.QPBT.WinImplications

theorem solution {P : _root_.MIPStarRE.QPBT.AdmissibleParams} {ε : ℝ}
    (S : _root_.MIPStarRE.QPBT.ProjectiveSetting P ε) (W : _root_.MIPStarRE.QPBT.PauliKind) :
    _root_.MIPStarRE.QPBT.consistencyDefect (_root_.MIPStarRE.QPBT.anticommTupleDist P)
        (fun ω a => _root_.MIPStarRE.QPBT.heteroKron
          ((S.pointTraceMeas .alice W (_root_.MIPStarRE.QPBT.WinImplications.selectedTuplePoint W ω)
            (_root_.MIPStarRE.QPBT.WinImplications.selectedTupleScalar W ω)).effect a) 1)
        (fun ω a => _root_.MIPStarRE.QPBT.heteroKron 1
          ((S.msVarBitMeas .bob (_root_.MIPStarRE.QPBT.WinImplications.selectedMsVar W) ω).effect a))
        S.toStrategy.ψ =
      _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.MIPStarRE.QPBT.anticommTupleDist P) (fun ω =>
        _root_.MIPStarRE.QPBT.outcomeEventWeight S.toStrategy
          (_root_.MIPStarRE.QPBT.ProjectiveSetting.pointQuestion P W (_root_.MIPStarRE.QPBT.WinImplications.selectedTuplePoint W ω))
          (_root_.MIPStarRE.QPBT.ProjectiveSetting.msQuestion P (.var (_root_.MIPStarRE.QPBT.WinImplications.selectedMsVar W))
            ω.1 ω.2.1 ω.2.2.1 ω.2.2.2)
          (fun A B => _root_.MIPStarRE.QPBT.WinImplications.pointTraceLabel P W ω A ≠
            _root_.MIPStarRE.QPBT.ProjectiveSetting.pairWAnswerOrZero B)) := by
  let qA : _root_.MIPStarRE.QPBT.PauliTuple P → _root_.MIPStarRE.QPBT.PauliQuestion P := fun ω =>
    _root_.MIPStarRE.QPBT.ProjectiveSetting.pointQuestion P W (_root_.MIPStarRE.QPBT.WinImplications.selectedTuplePoint W ω)
  let qB : _root_.MIPStarRE.QPBT.PauliTuple P → _root_.MIPStarRE.QPBT.PauliQuestion P := fun ω =>
    _root_.MIPStarRE.QPBT.ProjectiveSetting.msQuestion P (.var (_root_.MIPStarRE.QPBT.WinImplications.selectedMsVar W))
      ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
  let fA : _root_.MIPStarRE.QPBT.PauliTuple P → _root_.MIPStarRE.QPBT.PauliAnswer P → ZMod 2 := fun ω A =>
    _root_.MIPStarRE.QPBT.WinImplications.pointTraceLabel P W ω A
  let fB : _root_.MIPStarRE.QPBT.PauliTuple P → _root_.MIPStarRE.QPBT.PauliAnswer P → ZMod 2 := fun _ =>
    _root_.MIPStarRE.QPBT.ProjectiveSetting.pairWAnswerOrZero
  have h := _root_.MIPStarRE.QPBT.WinImplications.consistencyDefect_postprocess_eq_mismatch
    (_root_.MIPStarRE.QPBT.anticommTupleDist P) S.toStrategy qA qB fA fB
  have hA : ∀ ω c,
      _root_.MIPStarRE.QPBT.heteroKron
          ((S.pointTraceMeas .alice W (_root_.MIPStarRE.QPBT.WinImplications.selectedTuplePoint W ω)
            (_root_.MIPStarRE.QPBT.WinImplications.selectedTupleScalar W ω)).effect c)
          (1 : _root_.LIDT.MIPStarRE.Quantum.Op S.toStrategy.ιB) =
        _root_.MIPStarRE.QPBT.heteroKron (((S.toStrategy.A (qA ω)).postprocess (fA ω)).effect c)
          (1 : _root_.LIDT.MIPStarRE.Quantum.Op S.toStrategy.ιB) := by
    intro ω c
    congr 1
    unfold _root_.MIPStarRE.QPBT.ProjectiveSetting.pointTraceMeas _root_.MIPStarRE.QPBT.ProjectiveSetting.pointMeas fA
    rw [_root_.LIDT.MIPStarRE.Quantum.Measurement.postprocess_comp]
    rfl
  have hB : ∀ ω c,
      _root_.MIPStarRE.QPBT.heteroKron (1 : _root_.LIDT.MIPStarRE.Quantum.Op S.toStrategy.ιA)
          ((S.msVarBitMeas .bob (_root_.MIPStarRE.QPBT.WinImplications.selectedMsVar W) ω).effect c) =
        _root_.MIPStarRE.QPBT.heteroKron (1 : _root_.LIDT.MIPStarRE.Quantum.Op S.toStrategy.ιA)
          (((S.toStrategy.B (qB ω)).postprocess (fB ω)).effect c) := by
    intro ω c
    congr 1
    unfold _root_.MIPStarRE.QPBT.ProjectiveSetting.msVarBitMeas _root_.MIPStarRE.QPBT.ProjectiveSetting.msMeas fB qB
    rw [_root_.LIDT.MIPStarRE.Quantum.Measurement.postprocess_comp]
    have hmap : (_root_.MIPStarRE.QPBT.msBitOrZero ∘
        _root_.MIPStarRE.QPBT.ProjectiveSetting.msAnswerOrZero (P := P) (.var (_root_.MIPStarRE.QPBT.WinImplications.selectedMsVar W))) =
        _root_.MIPStarRE.QPBT.ProjectiveSetting.pairWAnswerOrZero (P := P) := by
      funext B
      cases B <;> rfl
    rw [Function.comp_def] at hmap
    rw [hmap]
    rfl
  calc
    _ = _root_.MIPStarRE.QPBT.consistencyDefect (_root_.MIPStarRE.QPBT.anticommTupleDist P)
        (fun ω c => _root_.MIPStarRE.QPBT.heteroKron
          (((S.toStrategy.A (qA ω)).postprocess (fA ω)).effect c) 1)
        (fun ω c => _root_.MIPStarRE.QPBT.heteroKron 1
          (((S.toStrategy.B (qB ω)).postprocess (fB ω)).effect c))
        S.toStrategy.ψ := _root_.MIPStarRE.QPBT.consistencyDefect_congr _ _ _ _ _ _ hA hB
    _ = _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.MIPStarRE.QPBT.anticommTupleDist P) (fun ω =>
        _root_.MIPStarRE.QPBT.outcomeEventWeight S.toStrategy (qA ω) (qB ω)
          (fun A B => fA ω A ≠ fB ω B)) := h
    _ = _ := by rfl
