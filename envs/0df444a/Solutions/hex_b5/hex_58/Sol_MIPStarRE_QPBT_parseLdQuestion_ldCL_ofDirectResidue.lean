-- Prove2me | solution 1 for MIPStarRE.QPBT.parseLdQuestion_ldCL_ofDirectResidue
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-27T21:25:06.310658+00:00
-- url     : https://prove2.me/submissions/7315e510-9c38-444b-a2d3-fb5f8919e202

-- Generated proof for MIPStarRE.QPBT.parseLdQuestion_ldCL_ofDirectResidue.
import Definitions.hex_34.hex_ec.Def_LIDT_MIPStarRE_LDT_Basic_AxisParallelLine
import Definitions.hex_2e.hex_d7.Def_LIDT_MIPStarRE_LDT_Basic_DiagonalLine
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
import Definitions.hex_60.hex_a0.Def_QPBT_QPBT_Algebra_FieldBasis
import Definitions.hex_5e.hex_c6.Def_QPBT_QPBT_Algebra_Lines
import Definitions.hex_15.hex_e3.Def_QPBT_QPBT_Combining_DirectLowDegree_Game
import Definitions.hex_b9.hex_d1.Def_QPBT_QPBT_Combining_DirectLowDegree_Geometry
import Definitions.hex_1e.hex_a4.Def_QPBT_QPBT_Combining_DirectLowDegree_Transport_Correspondence
import Definitions.hex_55.hex_df.Def_QPBT_QPBT_Test_LowDegreeGame
import Mathlib

namespace LIDT.MIPStarRE.LDT
end LIDT.MIPStarRE.LDT
namespace LIDT.MIPStarRE.Quantum
end LIDT.MIPStarRE.Quantum
namespace MIPStarRE.QPBT
end MIPStarRE.QPBT

/-!
# Question correspondence for the directly indexed low-degree game

The finite-field coordinates, polynomial answers, and question law of the
directly indexed game are equivalent to their seed-indexed and low individual
degree counterparts.

## References

- `references/qpbt-paper/08_classical_and_quantum_low_degree_tests.tex:31-458`
- `references/ldt-paper/test_definition.tex:98-151`
- `docs/paper-gaps/qpbt_ld-dimension-divisibility.tex`
-/



open scoped BigOperators MatrixOrder Matrix ComplexOrder

open MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT
open LIDT.MIPStarRE.Quantum



/-! ## Parameters and finite-field coordinates -/













/-! ## Bounded coefficient vectors -/

















/-! ## Parameters and answers of the two QPBT game presentations -/







/-! ## Parsing seed-indexed questions -/

theorem solution (L : _root_.MIPStarRE.QPBT.LdParams)
    (t : _root_.MIPStarRE.QPBT.LdType) (sample : _root_.MIPStarRE.QPBT.DirectLdSpace L.toDirectLdParams)
    (residue : Fin (L.q / L.m)) :
    _root_.MIPStarRE.QPBT.parseLdQuestion L
        (t, _root_.MIPStarRE.QPBT.ldCL L t (_root_.MIPStarRE.QPBT.ldSpaceOfDirectResidue L sample residue)) =
      (t, _root_.MIPStarRE.QPBT.directLdMap L.toDirectLdParams t sample) := by
  cases t with
  | point =>
    rfl
  | aline =>
      ext <;>
        simp only [_root_.MIPStarRE.QPBT.parseLdQuestion, _root_.MIPStarRE.QPBT.ldCL, _root_.MIPStarRE.QPBT.ldALineCL, _root_.MIPStarRE.QPBT.directLdMap,
          _root_.MIPStarRE.QPBT.ldSpaceOfDirectResidue, _root_.MIPStarRE.QPBT.ldSpaceOfDirectResidue_point, _root_.MIPStarRE.QPBT.LdSpace.seed,
          _root_.MIPStarRE.QPBT.chiIndex_seedOfIndexResidue]
      congr 1
  | dline =>
      ext <;>
        simp only [_root_.MIPStarRE.QPBT.parseLdQuestion, _root_.MIPStarRE.QPBT.ldCL, _root_.MIPStarRE.QPBT.ldDLineCL, _root_.MIPStarRE.QPBT.directLdMap,
          _root_.MIPStarRE.QPBT.ldSpaceOfDirectResidue, _root_.MIPStarRE.QPBT.ldSpaceOfDirectResidue_point,
          _root_.MIPStarRE.QPBT.ldSpaceOfDirectResidue_direction, _root_.MIPStarRE.QPBT.LdSpace.seed,
          _root_.MIPStarRE.QPBT.LdSpace.direction, _root_.MIPStarRE.QPBT.chiIndex_seedOfIndexResidue,
          _root_.MIPStarRE.QPBT.prefixProjection]
      rfl
