-- Prove2me | solution 1 for MIPStarRE.QPBT.honestMeasurement_commuting
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-28T03:09:24.666795+00:00
-- url     : https://prove2.me/submissions/3bb5e914-1b05-4352-b700-0af6c59e9ab5

-- Generated proof for MIPStarRE.QPBT.honestMeasurement_commuting.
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
import Definitions.hex_c3.hex_a7.Def_QPBT_QPBT_Algebra_LowDegreeCode
import Definitions.hex_85.hex_5d.Def_QPBT_QPBT_Games_DistanceTheorems_Support
import Definitions.hex_d4.hex_e4.Def_QPBT_QPBT_Games_StrategyClasses
import Definitions.hex_8e.hex_fd.Def_QPBT_QPBT_Test_Completeness_Commutation
import Definitions.hex_66.hex_29.Def_QPBT_QPBT_Test_Completeness_HonestStrategy_MeasurementFamily
import Definitions.hex_bc.hex_62.Def_QPBT_QPBT_Test_MagicSquare
import Definitions.hex_16.hex_4a.Def_QPBT_QPBT_Test_PauliBasisTest
import Mathlib
import Theorems.hex_86.hex_cc.Thm_MIPStarRE_QPBT_honestMagicMeasurement_ms_commute
import Theorems.hex_0d.hex_81.Thm_MIPStarRE_QPBT_honestMeasurement_commute_of_oriented
import Theorems.hex_2a.hex_ae.Thm_MIPStarRE_QPBT_pauliEdges_cases
import Theorems.hex_ab.hex_22.Thm_MIPStarRE_QPBT_pauliQuestionDistribution_pos_incidence

namespace LIDT.MIPStarRE.LDT
end LIDT.MIPStarRE.LDT
namespace LIDT.MIPStarRE.Quantum
end LIDT.MIPStarRE.Quantum
namespace MIPStarRE.QPBT
end MIPStarRE.QPBT

/- Source helpers from QPBT/Test/Completeness/HonestStrategy/MeasurementFamily.lean. -/
/-!
# The honest Pauli measurement family

This module collects the measurements of
`MIPStarRE.QPBT.Test.Completeness.HonestStrategy` into a single measurement
family indexed by the question type of the Pauli basis test.  Each honest
measurement acts on the tensor product of the Pauli register with the qubit
supplied to the Magic Square construction, and every outcome is relabelled into
the common answer alphabet of the test.  The results recorded here are the
projectivity and the symmetry of every effect of that family.

## References

The measurement family described here is the one displayed in the proof of
`lem:pauli-completeness`,
`references/qpbt-paper/08_classical_and_quantum_low_degree_tests.tex:1237-1360`;
blueprint `lem:pauli-completeness`.
-/

@[expose] public section

open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT hiding Measurement
open LIDT.MIPStarRE.Quantum

noncomputable section

/-! ### Tensor placement and relabeling -/

































/-! ### The total honest measurement family -/







































/-- The effects of one honest measurement commute with one another; this is the
commutation along the self-loops of the Pauli question graph in
`lem:pauli-completeness`, paper
`references/qpbt-paper/08_classical_and_quantum_low_degree_tests.tex:1364-1372`. -/
theorem honestMeasurement_self_commute (P : _root_.MIPStarRE.QPBT.AdmissibleParams) (t : _root_.MIPStarRE.QPBT.PauliType)
    (z : _root_.MIPStarRE.QPBT.PauliSpace P) (a b : _root_.MIPStarRE.QPBT.PauliAnswer P) :
    Commute ((_root_.MIPStarRE.QPBT.honestMeasurement P t z).effect a)
      ((_root_.MIPStarRE.QPBT.honestMeasurement P t z).effect b) := by
  by_cases hab : a = b
  · subst hab
    exact Commute.refl _
  · rw [commute_iff_eq,
      _root_.MIPStarRE.QPBT.DistanceCalculus.projective_effect_mul_effect_eq_zero _
        (_root_.MIPStarRE.QPBT.honestMeasurement_projective P t z) hab,
      _root_.MIPStarRE.QPBT.DistanceCalculus.projective_effect_mul_effect_eq_zero _
        (_root_.MIPStarRE.QPBT.honestMeasurement_projective P t z) (Ne.symm hab)]

end

end MIPStarRE.QPBT

/-!
# Commutation of the honest Pauli measurements

This module proves that the honest measurement family of
`MIPStarRE.QPBT.Test.Completeness.HonestStrategy.MeasurementFamily` has commuting effects
on every question pair of positive weight for the Pauli question sampler.  The
argument first characterises the supported question pairs as the typed
conditionally linear images of a single ambient coefficient vector along an edge
of the Pauli type graph, and then treats the five edge families of that graph.

## References

This is the commutation obligation in the proof of `lem:pauli-completeness`,
blueprint `lem:pauli-completeness`, paper
`references/qpbt-paper/08_classical_and_quantum_low_degree_tests.tex:1364-1382`.
-/



open scoped BigOperators Matrix MatrixOrder ComplexOrder

open MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT hiding Measurement
open LIDT.MIPStarRE.Quantum



set_option maxRecDepth 8000

/-! ### The supported question pairs -/







/-! ### Coarse-graining and tensor placement -/













/-! ### Honest measurements sharing a Pauli basis -/





/-! ### The Pair and Magic Square measurements -/







/-! ### Commutation along the Pauli type graph -/

theorem solution (P : _root_.MIPStarRE.QPBT.AdmissibleParams) :
    _root_.MIPStarRE.QPBT.IsCommutingOn (_root_.MIPStarRE.QPBT.pauliQuestionDistribution P)
      (fun q : _root_.MIPStarRE.QPBT.PauliQuestion P => _root_.MIPStarRE.QPBT.honestMeasurement P q.1 q.2)
      (fun q : _root_.MIPStarRE.QPBT.PauliQuestion P => _root_.MIPStarRE.QPBT.honestMeasurement P q.1 q.2) := by
  intro x y hxy a b
  obtain ⟨z, hedge, hx, hy⟩ := _root_.MIPStarRE.QPBT.pauliQuestionDistribution_pos_incidence P x y hxy
  change Commute ((_root_.MIPStarRE.QPBT.honestMeasurement P x.1 x.2).effect a)
    ((_root_.MIPStarRE.QPBT.honestMeasurement P y.1 y.2).effect b)
  rw [hx, hy]
  rcases _root_.MIPStarRE.QPBT.pauliEdges_cases hedge with heq | ⟨s₁, s₂, hs₁, hs₂, hms⟩ | hor | hor
  · rw [heq]
    exact _root_.MIPStarRE.QPBT.honestMeasurement_self_commute P y.1 _ a b
  · rw [hs₁, hs₂]
    exact _root_.MIPStarRE.QPBT.honestMagicMeasurement_ms_commute P (_root_.MIPStarRE.QPBT.pauliSharedProjection z) hms a b
  · exact _root_.MIPStarRE.QPBT.honestMeasurement_commute_of_oriented P hor z a b
  · exact (_root_.MIPStarRE.QPBT.honestMeasurement_commute_of_oriented P hor z b a).symm
