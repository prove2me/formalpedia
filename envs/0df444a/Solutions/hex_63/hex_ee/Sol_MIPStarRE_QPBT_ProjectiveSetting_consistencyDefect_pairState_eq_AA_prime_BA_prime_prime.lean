-- Prove2me | solution 1 for MIPStarRE.QPBT.ProjectiveSetting.consistencyDefect_pairState_eq_AA_prime_BA_prime_prime
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-28T00:20:48.055385+00:00
-- url     : https://prove2.me/submissions/f4983d13-bd8e-47b7-94ab-02478aae2955

-- Generated proof for MIPStarRE.QPBT.ProjectiveSetting.consistencyDefect_pairState_eq_AA'_BA''.
import Definitions.hex_34.hex_ec.Def_LIDT_MIPStarRE_LDT_Basic_AxisParallelLine
import Definitions.hex_2e.hex_d7.Def_LIDT_MIPStarRE_LDT_Basic_DiagonalLine
import Definitions.hex_b8.hex_85.Def_LIDT_MIPStarRE_LDT_Basic_Distribution
import Definitions.hex_20.hex_c0.Def_LIDT_MIPStarRE_LDT_Basic_DistributionAvg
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
import Definitions.hex_c3.hex_a7.Def_QPBT_QPBT_Algebra_LowDegreeCode
import Definitions.hex_d2.hex_99.Def_QPBT_QPBT_Combining_ExtendedLineGame
import Definitions.hex_13.hex_79.Def_QPBT_QPBT_Games_Consistency
import Definitions.hex_7c.hex_cf.Def_QPBT_QPBT_Games_Defs
import Definitions.hex_85.hex_5d.Def_QPBT_QPBT_Games_DistanceTheorems_Support
import Definitions.hex_f4.hex_84.Def_QPBT_QPBT_Observables_Defs
import Definitions.hex_73.hex_75.Def_QPBT_QPBT_Observables_ExpandedDefs
import Definitions.hex_16.hex_4a.Def_QPBT_QPBT_Test_PauliBasisTest
import Mathlib
import Mathlib.Analysis.MeanInequalitiesPow
import Theorems.hex_77.hex_4a.Thm_MIPStarRE_QPBT_ExtendedLineGame_stateQForm_pairState_eq_AA_prime_BA_prime_prime

namespace LIDT.MIPStarRE.LDT
end LIDT.MIPStarRE.LDT
namespace LIDT.MIPStarRE.Quantum
end LIDT.MIPStarRE.Quantum
namespace MIPStarRE.QPBT
end MIPStarRE.QPBT
namespace MIPStarRE.QPBT.ProjectiveSetting
end MIPStarRE.QPBT.ProjectiveSetting

/-!
# Pair-state consistency transport

This module transports consistency defects on the two-player expanded state to
the corresponding opposite placements on the six-register expanded state.

## References

These formalization-only identities support the application of `lem:pasting`
in `lem:qld-xz-lines`, from
`references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:950-963` and
`references/qpbt-paper/06_nonlocal_games_and_mipstar.tex:504-525`.
-/



open MIPStarRE.QPBT

open scoped MatrixOrder ComplexOrder

open LIDT.MIPStarRE.LDT hiding Measurement
open LIDT.MIPStarRE.Quantum



open MIPStarRE.QPBT.ProjectiveSetting

theorem solution
    {P : _root_.MIPStarRE.QPBT.AdmissibleParams} {ε : ℝ} (S : _root_.MIPStarRE.QPBT.ProjectiveSetting P ε)
    {Sample Outcome : Type*} [Fintype Sample] [DecidableEq Sample]
    [Fintype Outcome] [DecidableEq Outcome]
    (law : _root_.LIDT.MIPStarRE.LDT.Distribution Sample)
    (first : Sample → _root_.LIDT.MIPStarRE.Quantum.Measurement Outcome (S.ExpandedLocalSpace .alice))
    (second : Sample → _root_.LIDT.MIPStarRE.Quantum.Measurement Outcome (S.ExpandedLocalSpace .bob)) :
    _root_.MIPStarRE.QPBT.consistencyDefect law
        (fun sample answer => _root_.MIPStarRE.QPBT.heteroKron ((first sample).effect answer) 1)
        (fun sample answer => _root_.MIPStarRE.QPBT.heteroKron 1 ((second sample).effect answer))
        (_root_.MIPStarRE.QPBT.ExtendedLineGame.pairState S) =
      _root_.MIPStarRE.QPBT.consistencyDefect law
        (fun sample answer => S.place .AA' ((first sample).effect answer))
        (fun sample answer => S.place .BA'' ((second sample).effect answer))
        S.psiHat := by
  classical
  unfold _root_.MIPStarRE.QPBT.consistencyDefect
  apply _root_.LIDT.MIPStarRE.LDT.avgOver_congr
  intro sample
  apply Finset.sum_congr rfl
  intro firstAnswer _
  apply Finset.sum_congr rfl
  intro secondAnswer _
  by_cases hanswer : firstAnswer = secondAnswer
  · simp [hanswer]
  · simp only [if_neg hanswer]
    change _root_.MIPStarRE.QPBT.DistanceCalculus.stateQForm (_root_.MIPStarRE.QPBT.ExtendedLineGame.pairState S)
        (_root_.MIPStarRE.QPBT.heteroKron ((first sample).effect firstAnswer) 1 *
          _root_.MIPStarRE.QPBT.heteroKron 1 ((second sample).effect secondAnswer)) =
      _root_.MIPStarRE.QPBT.DistanceCalculus.stateQForm S.psiHat
        (S.place .AA' ((first sample).effect firstAnswer) *
          S.place .BA'' ((second sample).effect secondAnswer))
    rw [_root_.MIPStarRE.QPBT.heteroKron_mul, Matrix.mul_one, Matrix.one_mul]
    exact _root_.MIPStarRE.QPBT.ExtendedLineGame.stateQForm_pairState_eq_AA_prime_BA_prime_prime S _ _
      (Matrix.nonneg_iff_posSemidef.mp ((first sample).pos firstAnswer)).isHermitian
      (Matrix.nonneg_iff_posSemidef.mp ((second sample).pos secondAnswer)).isHermitian
