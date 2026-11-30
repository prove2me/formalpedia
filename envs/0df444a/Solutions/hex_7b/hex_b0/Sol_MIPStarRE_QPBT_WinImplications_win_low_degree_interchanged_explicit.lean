-- Prove2me | solution 1 for MIPStarRE.QPBT.WinImplications.win_low_degree_interchanged_explicit
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-28T02:27:10.374733+00:00
-- url     : https://prove2.me/submissions/3dcedea6-6f30-43de-a55a-0e0e9d4b3b4a

-- Generated proof for MIPStarRE.QPBT.WinImplications.win_low_degree_interchanged_explicit.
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
import Definitions.hex_0f.hex_41.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_Order
import Definitions.hex_c1.hex_e3.Def_LIDT_MIPStarRE_Quantum_Measurement
import Definitions.hex_60.hex_a0.Def_QPBT_QPBT_Algebra_FieldBasis
import Definitions.hex_90.hex_d1.Def_QPBT_QPBT_Algebra_Pauli
import Definitions.hex_fd.hex_32.Def_QPBT_QPBT_Games_CondLinear
import Definitions.hex_13.hex_79.Def_QPBT_QPBT_Games_Consistency
import Definitions.hex_7c.hex_cf.Def_QPBT_QPBT_Games_Defs
import Definitions.hex_6b.hex_c7.Def_QPBT_QPBT_Games_DistributionAux
import Definitions.hex_f4.hex_84.Def_QPBT_QPBT_Observables_Defs
import Definitions.hex_30.hex_0b.Def_QPBT_QPBT_Observables_LineDefs
import Definitions.hex_90.hex_38.Def_QPBT_QPBT_Observables_WinImplications_ApproxLines
import Definitions.hex_db.hex_5b.Def_QPBT_QPBT_Observables_WinImplications_Averages
import Definitions.hex_cd.hex_4c.Def_QPBT_QPBT_Observables_WinImplications_Interchange
import Definitions.hex_8e.hex_e3.Def_QPBT_QPBT_Observables_WinImplications_LowDegree
import Definitions.hex_ad.hex_af.Def_QPBT_QPBT_Observables_WinImplications_Setup
import Definitions.hex_55.hex_df.Def_QPBT_QPBT_Test_LowDegreeGame
import Definitions.hex_bc.hex_62.Def_QPBT_QPBT_Test_MagicSquare
import Definitions.hex_16.hex_4a.Def_QPBT_QPBT_Test_PauliBasisTest
import Mathlib
import Theorems.hex_c3.hex_50.Thm_LIDT_MIPStarRE_LDT_Distribution_IsProbability_map
import Theorems.hex_17.hex_89.Thm_MIPStarRE_QPBT_WinImplications_alineLabels_eq_of_win
import Theorems.hex_55.hex_33.Thm_MIPStarRE_QPBT_WinImplications_avgOver_mix
import Theorems.hex_18.hex_9b.Thm_MIPStarRE_QPBT_WinImplications_avgOver_uniform_fixed_le_card_mul_prod
import Theorems.hex_bf.hex_35.Thm_MIPStarRE_QPBT_WinImplications_dlineLabels_eq_of_win
import Theorems.hex_13.hex_b1.Thm_MIPStarRE_QPBT_WinImplications_lowDegreeConsistency_eq_mismatch_interchanged
import Theorems.hex_8a.hex_7b.Thm_MIPStarRE_QPBT_WinImplications_pauliCL_aline_eq
import Theorems.hex_99.hex_74.Thm_MIPStarRE_QPBT_WinImplications_pauliCL_dline_eq
import Theorems.hex_b3.hex_8d.Thm_MIPStarRE_QPBT_outcome_event_weight_mono
import Theorems.hex_b6.hex_c0.Thm_MIPStarRE_QPBT_rejectionMass_eq_one_sub_value

namespace LIDT.MIPStarRE.LDT
end LIDT.MIPStarRE.LDT
namespace LIDT.MIPStarRE.Quantum
end LIDT.MIPStarRE.Quantum
namespace MIPStarRE.QPBT
end MIPStarRE.QPBT
namespace MIPStarRE.QPBT.WinImplications
end MIPStarRE.QPBT.WinImplications

/- Source helpers from QPBT/Games/Defs.lean. -/
/-!
# Games, tensor-product strategies, and value

This file provides the finite game carrier used by the Pauli basis test.  Pure
states are vectors in `EuclideanSpace`, and POVMs use the project's matrix
`Measurement` structure.

## References

The source-facing nodes are blueprint `def:game`, `def:povm-conventions`,
`def:tensor-product-strategy`, and `def:tensor-product-value`.
The paper origin is `references/qpbt-paper/06_nonlocal_games_and_mipstar.tex:10-57`.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT
open LIDT.MIPStarRE.Quantum



attribute [instance] _root_.MIPStarRE.QPBT.Game.questionAFintype _root_.MIPStarRE.QPBT.Game.questionBFintype
  _root_.MIPStarRE.QPBT.Game.answerAFintype _root_.MIPStarRE.QPBT.Game.answerBFintype _root_.MIPStarRE.QPBT.Game.questionADecidableEq
  _root_.MIPStarRE.QPBT.Game.questionBDecidableEq _root_.MIPStarRE.QPBT.Game.answerADecidableEq _root_.MIPStarRE.QPBT.Game.answerBDecidableEq









attribute [instance] _root_.MIPStarRE.QPBT.Strategy.ιAFintype _root_.MIPStarRE.QPBT.Strategy.ιBFintype
  _root_.MIPStarRE.QPBT.Strategy.ιADecidableEq _root_.MIPStarRE.QPBT.Strategy.ιBDecidableEq



/-! ### Algebra of the tensor placement

The shared tensor-placement API.  These identities are used both by the perfect
Magic Square strategy (blueprint `thm:ms-from-ac`) and by the rigidity transfer
step (blueprint `thm:ms-rigidity`), so they live
with the definition rather than in either development. -/





















/- The Euclidean linear map is the shared action used by the value and distance
functionals.  Keeping it at the Euclidean-space level avoids accidentally
using the function-space supremum norm of `Matrix.mulVec`. -/














/-- Every answer-pair Born weight is nonnegative.  This is formalization-only
support for the probability expression in `def:tensor-product-value`. -/
theorem outcomeWeight_nonneg {G : _root_.MIPStarRE.QPBT.Game} (S : _root_.MIPStarRE.QPBT.Strategy G)
    (x : G.QuestionA) (y : G.QuestionB) (a : G.AnswerA) (b : G.AnswerB) :
    0 ≤ _root_.MIPStarRE.QPBT.outcomeWeight S x y a b := by
  unfold _root_.MIPStarRE.QPBT.outcomeWeight _root_.MIPStarRE.QPBT.applyOperatorToState _root_.MIPStarRE.QPBT.heteroKron
  exact
    (Matrix.isPositive_toEuclideanLin_iff.mpr
      (Matrix.nonneg_iff_posSemidef.mp
        (_root_.LIDT.MIPStarRE.Quantum.kronecker_nonneg ((S.A x).pos a) ((S.B y).pos b)))).re_inner_nonneg_right S.ψ










/-- Every answer event has nonnegative Born weight. -/
theorem outcome_event_weight_nonneg {G : _root_.MIPStarRE.QPBT.Game} (S : _root_.MIPStarRE.QPBT.Strategy G)
    (x : G.QuestionA) (y : G.QuestionB)
    (E : G.AnswerA → G.AnswerB → Prop) [DecidableRel E] :
    0 ≤ _root_.MIPStarRE.QPBT.outcomeEventWeight S x y E := by
  unfold _root_.MIPStarRE.QPBT.outcomeEventWeight
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
    split_ifs
    · exact _root_.MIPStarRE.QPBT.outcomeWeight_nonneg S x y a b
    · exact le_rfl














end MIPStarRE.QPBT

/- Source helpers from QPBT/Observables/WinImplications/Interchange.lean. -/
/-!
# Interchange of the tensor factors in the winning implications

This module collects the statements shared by the operator-distance companions
of the winning implications and by their factor-interchanged forms: transport of
the state-dependent distance along the interchange of the two tensor factors,
the constant-factor passage from consistency to distance, the reversed
verifier edges, and the clause-by-clause symmetry of the Pauli win predicate
on the ordered type pairs that the implications use.

## References

The declarations support the trailing clause of `lem:qld-win-implications` in
`blueprint/src/chapter/ch14_qpbt_observables.tex:616-706`. Their paper source
is `references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:192-267`,
whose closing sentences at lines 227 and 263-264 state both companions.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT hiding Measurement
open LIDT.MIPStarRE.Quantum

noncomputable section

namespace WinImplications

/-! ## Transport of the distance functional along the factor interchange -/

















/-! ## Reversed verifier edges

The Pauli type graph is a set of unordered pairs, so every ordered edge used by
the exact implications has its reverse in the graph. The reversed edges carry
the interchanged conclusions of `lem:qld-win-implications`, blueprint
`ch14_qpbt_observables.tex:701-703`. -/













/-! ## Symmetry of the win predicate on the subtests used here

`def:pauli-win-predicate` lists every clause together with its mirror image, so
on each ordered type pair occurring in `lem:qld-win-implications` exchanging the
two questions and the two answers leaves the predicate unchanged. Paper
`08_classical_and_quantum_low_degree_tests.tex:1126-1225`, blueprint
`ch13_qpbt_test.tex:410-449`. -/

/-- Point/axis-line clause symmetry. -/
theorem win_symm_point_aline (P : _root_.MIPStarRE.QPBT.AdmissibleParams) (W : _root_.MIPStarRE.QPBT.PauliKind)
    (x y : _root_.MIPStarRE.QPBT.PauliSpace P) (A B : _root_.MIPStarRE.QPBT.PauliAnswer P) :
    _root_.MIPStarRE.QPBT.pauliWinPredicate P (.point W, x) (.aline W, y) A B =
      _root_.MIPStarRE.QPBT.pauliWinPredicate P (.aline W, y) (.point W, x) B A := by
  cases A <;> cases B <;>
    simp [_root_.MIPStarRE.QPBT.pauliWinPredicate, _root_.MIPStarRE.QPBT.validPauliAnswer, eq_comm]

/-- Point/diagonal-line clause symmetry. -/
theorem win_symm_point_dline (P : _root_.MIPStarRE.QPBT.AdmissibleParams) (W : _root_.MIPStarRE.QPBT.PauliKind)
    (x y : _root_.MIPStarRE.QPBT.PauliSpace P) (A B : _root_.MIPStarRE.QPBT.PauliAnswer P) :
    _root_.MIPStarRE.QPBT.pauliWinPredicate P (.point W, x) (.dline W, y) A B =
      _root_.MIPStarRE.QPBT.pauliWinPredicate P (.dline W, y) (.point W, x) B A := by
  cases A <;> cases B <;>
    simp [_root_.MIPStarRE.QPBT.pauliWinPredicate, _root_.MIPStarRE.QPBT.validPauliAnswer, eq_comm]









/-! ## Numeric bookkeeping -/





end WinImplications

end

end MIPStarRE.QPBT

/- Source helpers from QPBT/Observables/WinImplications/LowDegree.lean. -/
attribute [local instance] _root_.MIPStarRE.QPBT.WinImplications.instDecidableRel_qPBT
attribute [local instance] _root_.MIPStarRE.QPBT.WinImplications.linePointFintypeCanonical
/-!
# Low-degree winning implications

This module proves the exact line-point and Pauli-basis consistency bounds.

## References

The line-point and Pauli-basis consistency theorems prove items 2 and 3
of `lem:qld-win-implications`
from `references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:192-267`
and blueprint `lem:qld-win-implications` and `lem:qld-win-implications-obs`.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT hiding Measurement
open LIDT.MIPStarRE.Quantum

noncomputable section

namespace WinImplications















/-- Uniform Pauli seeds have the uniform low-degree marginal in either basis. -/
theorem avgOver_pauliToLd_uniform (P : _root_.MIPStarRE.QPBT.AdmissibleParams) (W : _root_.MIPStarRE.QPBT.PauliKind)
    (f : _root_.MIPStarRE.QPBT.LdSpace P.toLdParams → ℝ) :
    _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.MIPStarRE.QPBT.PauliSpace P)) (fun z => f (_root_.MIPStarRE.QPBT.pauliToLd P W z)) =
      _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.MIPStarRE.QPBT.LdSpace P.toLdParams)) f := by
  exact _root_.LIDT.MIPStarRE.LDT.avgOver_uniform_equiv_fst (pauliLdSplit P W) f





/-- The point conditioning map produces the typed point content. -/
theorem pauliCL_point_eq (P : _root_.MIPStarRE.QPBT.AdmissibleParams) (W : _root_.MIPStarRE.QPBT.PauliKind)
    (z : _root_.MIPStarRE.QPBT.PauliSpace P) :
    _root_.MIPStarRE.QPBT.pauliCL P (.point W) z =
      _root_.MIPStarRE.QPBT.ProjectiveSetting.contentOfPoint P W (_root_.MIPStarRE.QPBT.pauliToLd P W z).point := by
  funext i
  rcases i with ((((j | j) | u) | j) | u) | u <;> cases W <;> rfl








































































end WinImplications

end

end MIPStarRE.QPBT

/- Source helpers from QPBT/Test/PauliBasisTest.lean. -/
/-!
# The Pauli basis test

This file supplies the finite question and answer alphabets, the typed
conditionally-linear question sampler, and the Boolean win predicate for the
Pauli basis test.  The quantitative soundness theorem is isolated in
`Soundness.lean`.

## References

The source-facing nodes are blueprint `def:admissible`,
`def:pauli-question-distribution`, and `def:pauli-win-predicate`; their paper origin is
`references/qpbt-paper/08_classical_and_quantum_low_degree_tests.tex:908-1225`.
-/

@[expose] public section

open scoped BigOperators

namespace MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT

noncomputable section



















/- The nested sum is the fixed register order
`V_X ⊕ V_Z ⊕ V_I ⊕ V_V ⊕ V_{R_X} ⊕ V_{R_Z}` from the blueprint. -/


















































set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
-- Deciding the cardinality unfolds the nested finite sum and product alphabets.
/-- The ordered carrier of the Pauli question graph has `86` edges: its
`26` loops occur once, while its `30` non-loop undirected edges occur in both
orientations. This finite computation supports the explicit quantitative
baseline for `thm:pauli`; the graph itself is unchanged. -/
theorem pauli_edge_card : Fintype.card _root_.MIPStarRE.QPBT.PauliEdge = 86 := by
  decide





































end

end MIPStarRE.QPBT

/- Source helpers from QPBT/Observables/WinImplications/ApproxLines.lean. -/
attribute [local instance] _root_.MIPStarRE.QPBT.WinImplications.pauliEdgeNonemptyApproxLines
/-!
# Approximate winning implications for the line and point subtests

This module proves the operator-distance companions, with their
factor-interchanged forms, of the consistency check, the low-degree check,
and the Pauli basis consistency check.

## References

The declarations support the trailing clause of `lem:qld-win-implications` in
`blueprint/src/chapter/ch14_qpbt_observables.tex:614-702`. Their paper source
is `references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:192-267`,
whose closing sentences at lines 227 and 263-264 state both companions.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT hiding Measurement
open LIDT.MIPStarRE.Quantum

noncomputable section

namespace WinImplications



/-! ## Consistency check -/



/-! ## Low-degree check -/

/-- Reversed-orientation axis-line mismatch is contained in rejection. Paper
`14_analysis_of_the_pauli_basis_test.tex:200-204,227`. -/
theorem alineMismatch_le_rejection_interchanged {P : _root_.MIPStarRE.QPBT.AdmissibleParams} {ε : ℝ}
    (S : _root_.MIPStarRE.QPBT.ProjectiveSetting P ε) (W : _root_.MIPStarRE.QPBT.PauliKind) (z : _root_.MIPStarRE.QPBT.PauliSpace P) :
    _root_.MIPStarRE.QPBT.outcomeEventWeight S.toStrategy
        ((.point W), _root_.MIPStarRE.QPBT.pauliCL P (.point W) z)
        ((.aline W), _root_.MIPStarRE.QPBT.pauliCL P (.aline W) z)
        (fun A B =>
          some (_root_.MIPStarRE.QPBT.ProjectiveSetting.pointAnswerOrZero A) ≠
            _root_.MIPStarRE.QPBT.evalOpt
              (_root_.MIPStarRE.QPBT.aLineDescOf P.toLdParams
                (_root_.MIPStarRE.QPBT.ldALineCL P.toLdParams (_root_.MIPStarRE.QPBT.pauliToLd P W z)))
              (_root_.MIPStarRE.QPBT.pauliToLd P W z).point
              (_root_.MIPStarRE.QPBT.ProjectiveSetting.lineAnswerOrZero P
                (_root_.MIPStarRE.QPBT.aLineDescOf P.toLdParams
                  (_root_.MIPStarRE.QPBT.ldALineCL P.toLdParams (_root_.MIPStarRE.QPBT.pauliToLd P W z))) B)) ≤
      _root_.MIPStarRE.QPBT.WinImplications.pauliRejectionAt S.toStrategy (_root_.MIPStarRE.QPBT.WinImplications.pointAlineEdge W) z := by
  apply _root_.MIPStarRE.QPBT.outcome_event_weight_mono
  intro A B hne
  change _root_.MIPStarRE.QPBT.pauliWinPredicate P _ _ A B = false
  apply Bool.eq_false_iff.mpr
  intro htrue
  exact hne (_root_.MIPStarRE.QPBT.WinImplications.alineLabels_eq_of_win P W z B A
    ((_root_.MIPStarRE.QPBT.WinImplications.win_symm_point_aline P W _ _ A B).symm.trans htrue)).symm

/-- Reversed-orientation diagonal-line mismatch is contained in rejection. Paper
`14_analysis_of_the_pauli_basis_test.tex:200-204,227`. -/
theorem dlineMismatch_le_rejection_interchanged {P : _root_.MIPStarRE.QPBT.AdmissibleParams} {ε : ℝ}
    (S : _root_.MIPStarRE.QPBT.ProjectiveSetting P ε) (W : _root_.MIPStarRE.QPBT.PauliKind) (z : _root_.MIPStarRE.QPBT.PauliSpace P) :
    _root_.MIPStarRE.QPBT.outcomeEventWeight S.toStrategy
        ((.point W), _root_.MIPStarRE.QPBT.pauliCL P (.point W) z)
        ((.dline W), _root_.MIPStarRE.QPBT.pauliCL P (.dline W) z)
        (fun A B =>
          some (_root_.MIPStarRE.QPBT.ProjectiveSetting.pointAnswerOrZero A) ≠
            _root_.MIPStarRE.QPBT.evalOpt
              (_root_.MIPStarRE.QPBT.dLineDescOf P.toLdParams
                (_root_.MIPStarRE.QPBT.ldDLineCL P.toLdParams (_root_.MIPStarRE.QPBT.pauliToLd P W z)))
              (_root_.MIPStarRE.QPBT.pauliToLd P W z).point
              (_root_.MIPStarRE.QPBT.ProjectiveSetting.lineAnswerOrZero P
                (_root_.MIPStarRE.QPBT.dLineDescOf P.toLdParams
                  (_root_.MIPStarRE.QPBT.ldDLineCL P.toLdParams (_root_.MIPStarRE.QPBT.pauliToLd P W z))) B)) ≤
      _root_.MIPStarRE.QPBT.WinImplications.pauliRejectionAt S.toStrategy (_root_.MIPStarRE.QPBT.WinImplications.pointDlineEdge W) z := by
  apply _root_.MIPStarRE.QPBT.outcome_event_weight_mono
  intro A B hne
  change _root_.MIPStarRE.QPBT.pauliWinPredicate P _ _ A B = false
  apply Bool.eq_false_iff.mpr
  intro htrue
  exact hne (_root_.MIPStarRE.QPBT.WinImplications.dlineLabels_eq_of_win P W z B A
    ((_root_.MIPStarRE.QPBT.WinImplications.win_symm_point_dline P W _ _ A B).symm.trans htrue)).symm



/-- The reversed axis component of the line sampler is the Pauli axis branch. -/
theorem avg_alineMismatch_eq_source_interchanged {P : _root_.MIPStarRE.QPBT.AdmissibleParams} {ε : ℝ}
    (S : _root_.MIPStarRE.QPBT.ProjectiveSetting P ε) (W : _root_.MIPStarRE.QPBT.PauliKind) :
    _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.MIPStarRE.QPBT.aLinePointDist P.toLdParams)
        (_root_.MIPStarRE.QPBT.WinImplications.lowDegreeMismatchMassInterchanged S W) =
      _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.MIPStarRE.QPBT.PauliSpace P)) (fun z =>
        _root_.MIPStarRE.QPBT.outcomeEventWeight S.toStrategy
          ((.point W), _root_.MIPStarRE.QPBT.pauliCL P (.point W) z)
          ((.aline W), _root_.MIPStarRE.QPBT.pauliCL P (.aline W) z)
          (fun A B =>
            some (_root_.MIPStarRE.QPBT.ProjectiveSetting.pointAnswerOrZero A) ≠
              _root_.MIPStarRE.QPBT.evalOpt
                (_root_.MIPStarRE.QPBT.aLineDescOf P.toLdParams
                  (_root_.MIPStarRE.QPBT.ldALineCL P.toLdParams (_root_.MIPStarRE.QPBT.pauliToLd P W z)))
                (_root_.MIPStarRE.QPBT.pauliToLd P W z).point
                (_root_.MIPStarRE.QPBT.ProjectiveSetting.lineAnswerOrZero P
                  (_root_.MIPStarRE.QPBT.aLineDescOf P.toLdParams
                    (_root_.MIPStarRE.QPBT.ldALineCL P.toLdParams (_root_.MIPStarRE.QPBT.pauliToLd P W z))) B))) := by
  unfold _root_.MIPStarRE.QPBT.aLinePointDist _root_.MIPStarRE.QPBT.clDistribution
  rw [_root_.LIDT.MIPStarRE.LDT.Distribution.avgOver_map, _root_.LIDT.MIPStarRE.LDT.Distribution.avgOver_map]
  rw [← _root_.MIPStarRE.QPBT.WinImplications.avgOver_pauliToLd_uniform P W]
  apply _root_.LIDT.MIPStarRE.LDT.avgOver_congr
  intro z
  rw [_root_.MIPStarRE.QPBT.WinImplications.pauliCL_aline_eq, _root_.MIPStarRE.QPBT.WinImplications.pauliCL_point_eq]
  rfl

/-- The reversed diagonal component of the line sampler is the Pauli branch. -/
theorem avg_dlineMismatch_eq_source_interchanged {P : _root_.MIPStarRE.QPBT.AdmissibleParams} {ε : ℝ}
    (S : _root_.MIPStarRE.QPBT.ProjectiveSetting P ε) (W : _root_.MIPStarRE.QPBT.PauliKind) :
    _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.MIPStarRE.QPBT.dLinePointDist P.toLdParams)
        (_root_.MIPStarRE.QPBT.WinImplications.lowDegreeMismatchMassInterchanged S W) =
      _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.MIPStarRE.QPBT.PauliSpace P)) (fun z =>
        _root_.MIPStarRE.QPBT.outcomeEventWeight S.toStrategy
          ((.point W), _root_.MIPStarRE.QPBT.pauliCL P (.point W) z)
          ((.dline W), _root_.MIPStarRE.QPBT.pauliCL P (.dline W) z)
          (fun A B =>
            some (_root_.MIPStarRE.QPBT.ProjectiveSetting.pointAnswerOrZero A) ≠
              _root_.MIPStarRE.QPBT.evalOpt
                (_root_.MIPStarRE.QPBT.dLineDescOf P.toLdParams
                  (_root_.MIPStarRE.QPBT.ldDLineCL P.toLdParams (_root_.MIPStarRE.QPBT.pauliToLd P W z)))
                (_root_.MIPStarRE.QPBT.pauliToLd P W z).point
                (_root_.MIPStarRE.QPBT.ProjectiveSetting.lineAnswerOrZero P
                  (_root_.MIPStarRE.QPBT.dLineDescOf P.toLdParams
                    (_root_.MIPStarRE.QPBT.ldDLineCL P.toLdParams (_root_.MIPStarRE.QPBT.pauliToLd P W z))) B))) := by
  unfold _root_.MIPStarRE.QPBT.dLinePointDist _root_.MIPStarRE.QPBT.clDistribution
  rw [_root_.LIDT.MIPStarRE.LDT.Distribution.avgOver_map, _root_.LIDT.MIPStarRE.LDT.Distribution.avgOver_map]
  rw [← _root_.MIPStarRE.QPBT.WinImplications.avgOver_pauliToLd_uniform P W]
  apply _root_.LIDT.MIPStarRE.LDT.avgOver_congr
  intro z
  rw [_root_.MIPStarRE.QPBT.WinImplications.pauliCL_dline_eq, _root_.MIPStarRE.QPBT.WinImplications.pauliCL_point_eq]
  rfl









/-! ## Pauli basis consistency check -/













end WinImplications

end

end MIPStarRE.QPBT

/- Source helpers from QPBT/Observables/WinImplications/Averages.lean. -/
/-!
# Averaging lemmas for winning implications

This module derives the finite conditioning and fixed-edge rejection bounds
used by all seven exact winning implications.

## References

The formalization-only averaging and conditioning auxiliaries support items 1–7
of `lem:qld-win-implications`
from `references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:192-267`
and blueprint `lem:qld-win-implications` and `lem:qld-win-implications-obs`.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT hiding Measurement
open LIDT.MIPStarRE.Quantum

noncomputable section

namespace WinImplications

scoped instance pauliEdgeNonempty : Nonempty _root_.MIPStarRE.QPBT.PauliEdge := _root_.MIPStarRE.QPBT.pauliEdge_nonempty



















/-- Rejection mass at every fixed edge and seed is nonnegative. -/
theorem pauliRejectionAt_nonneg {P : _root_.MIPStarRE.QPBT.AdmissibleParams}
    (S : _root_.MIPStarRE.QPBT.Strategy (_root_.MIPStarRE.QPBT.pauliBasisTest P)) (e : _root_.MIPStarRE.QPBT.PauliEdge) (z : _root_.MIPStarRE.QPBT.PauliSpace P) :
    0 ≤ _root_.MIPStarRE.QPBT.WinImplications.pauliRejectionAt S e z := by
  exact _root_.MIPStarRE.QPBT.outcome_event_weight_nonneg S _ _ _

/-- Formalization-only auxiliary for items 1–7 of `lem:qld-win-implications`:
the average rejection mass of a finite game is one minus its value. -/
theorem rejectionEventAverage_eq_one_sub_value {G : _root_.MIPStarRE.QPBT.Game} (S : _root_.MIPStarRE.QPBT.Strategy G) :
    _root_.LIDT.MIPStarRE.LDT.avgOver G.μ (fun questions =>
      _root_.MIPStarRE.QPBT.outcomeEventWeight S questions.1 questions.2 fun a b =>
        G.decide questions.1 questions.2 a b = false) =
      1 - S.value := by
  classical
  simpa only [_root_.MIPStarRE.QPBT.outcomeEventWeight, Bool.eq_false_iff, ite_not] using
    _root_.MIPStarRE.QPBT.rejectionMass_eq_one_sub_value S

/-- Winning bounds the global rejection average. -/
theorem pauliRejectionAverage_le_error {P : _root_.MIPStarRE.QPBT.AdmissibleParams} {ε : ℝ}
    (S : _root_.MIPStarRE.QPBT.ProjectiveSetting P ε) :
    _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.MIPStarRE.QPBT.PauliEdge × _root_.MIPStarRE.QPBT.PauliSpace P))
        (fun ez => _root_.MIPStarRE.QPBT.WinImplications.pauliRejectionAt S.toStrategy ez.1 ez.2) ≤ ε := by
  have havg : _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.MIPStarRE.QPBT.PauliEdge × _root_.MIPStarRE.QPBT.PauliSpace P))
      (fun ez => _root_.MIPStarRE.QPBT.WinImplications.pauliRejectionAt S.toStrategy ez.1 ez.2) =
      1 - S.toStrategy.value := by
    rw [← _root_.MIPStarRE.QPBT.WinImplications.rejectionEventAverage_eq_one_sub_value S.toStrategy]
    unfold _root_.MIPStarRE.QPBT.pauliBasisTest _root_.MIPStarRE.QPBT.pauliQuestionDistribution
    rw [_root_.LIDT.MIPStarRE.LDT.Distribution.avgOver_map]
    rfl
  rw [havg]
  linarith [S.win]

/-- Fixing one verifier edge costs at most the cardinality of the finite edge graph. -/
theorem fixedEdgeRejection_le_error {P : _root_.MIPStarRE.QPBT.AdmissibleParams} {ε : ℝ}
    (S : _root_.MIPStarRE.QPBT.ProjectiveSetting P ε) (e : _root_.MIPStarRE.QPBT.PauliEdge) :
    _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.MIPStarRE.QPBT.PauliSpace P)) (_root_.MIPStarRE.QPBT.WinImplications.pauliRejectionAt S.toStrategy e) ≤
      (Fintype.card _root_.MIPStarRE.QPBT.PauliEdge : ℝ) * ε := by
  calc
    _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.MIPStarRE.QPBT.PauliSpace P)) (_root_.MIPStarRE.QPBT.WinImplications.pauliRejectionAt S.toStrategy e) ≤
        (Fintype.card _root_.MIPStarRE.QPBT.PauliEdge : ℝ) *
          _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.MIPStarRE.QPBT.PauliEdge × _root_.MIPStarRE.QPBT.PauliSpace P))
            (fun ez => _root_.MIPStarRE.QPBT.WinImplications.pauliRejectionAt S.toStrategy ez.1 ez.2) := by
      exact _root_.MIPStarRE.QPBT.WinImplications.avgOver_uniform_fixed_le_card_mul_prod _
        (fun edge z => _root_.MIPStarRE.QPBT.WinImplications.pauliRejectionAt_nonneg S.toStrategy edge z) e
    _ ≤ (Fintype.card _root_.MIPStarRE.QPBT.PauliEdge : ℝ) * ε := by
      exact mul_le_mul_of_nonneg_left (_root_.MIPStarRE.QPBT.WinImplications.pauliRejectionAverage_le_error S)
        (Nat.cast_nonneg _)


end WinImplications

end

end MIPStarRE.QPBT

/-!
# Approximate winning implications for the line and point subtests

This module proves the operator-distance companions, with their
factor-interchanged forms, of the consistency check, the low-degree check,
and the Pauli basis consistency check.

## References

The declarations support the trailing clause of `lem:qld-win-implications` in
`blueprint/src/chapter/ch14_qpbt_observables.tex:614-702`. Their paper source
is `references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:192-267`,
whose closing sentences at lines 227 and 263-264 state both companions.
-/



open scoped BigOperators Matrix ComplexOrder

open MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT hiding Measurement
open LIDT.MIPStarRE.Quantum



open MIPStarRE.QPBT.WinImplications



/-! ## Consistency check -/



/-! ## Low-degree check -/
attribute [local instance] _root_.MIPStarRE.QPBT.WinImplications.pauliEdgeNonemptyApproxLines

theorem solution :
    ∀ (P : _root_.MIPStarRE.QPBT.AdmissibleParams) (ε : ℝ) (S : _root_.MIPStarRE.QPBT.ProjectiveSetting P ε),
      0 ≤ ε → ∀ W : _root_.MIPStarRE.QPBT.PauliKind,
      _root_.MIPStarRE.QPBT.consistencyDefect (_root_.MIPStarRE.QPBT.linePointDist P.toLdParams)
        (fun sample a => _root_.MIPStarRE.QPBT.heteroKron
          ((S.pointMeasOption .alice W sample.2).effect a) 1)
        (fun sample a => _root_.MIPStarRE.QPBT.heteroKron 1
          ((S.lineEvalMeas .bob W sample.1 sample.2).effect a))
        S.toStrategy.ψ ≤ 86 * ε := by
  intro P ε S _ W
  rw [_root_.MIPStarRE.QPBT.WinImplications.lowDegreeConsistency_eq_mismatch_interchanged]
  have ha : _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.MIPStarRE.QPBT.aLinePointDist P.toLdParams)
      (_root_.MIPStarRE.QPBT.WinImplications.lowDegreeMismatchMassInterchanged S W) ≤
      (Fintype.card _root_.MIPStarRE.QPBT.PauliEdge : ℝ) * ε := by
    rw [_root_.MIPStarRE.QPBT.WinImplications.avg_alineMismatch_eq_source_interchanged]
    calc
      _ ≤ _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.MIPStarRE.QPBT.PauliSpace P))
          (_root_.MIPStarRE.QPBT.WinImplications.pauliRejectionAt S.toStrategy (_root_.MIPStarRE.QPBT.WinImplications.pointAlineEdge W)) := by
        apply _root_.LIDT.MIPStarRE.LDT.avgOver_mono
        intro z
        exact _root_.MIPStarRE.QPBT.WinImplications.alineMismatch_le_rejection_interchanged S W z
      _ ≤ (Fintype.card _root_.MIPStarRE.QPBT.PauliEdge : ℝ) * ε :=
        _root_.MIPStarRE.QPBT.WinImplications.fixedEdgeRejection_le_error S _
  have hd : _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.MIPStarRE.QPBT.dLinePointDist P.toLdParams)
      (_root_.MIPStarRE.QPBT.WinImplications.lowDegreeMismatchMassInterchanged S W) ≤
      (Fintype.card _root_.MIPStarRE.QPBT.PauliEdge : ℝ) * ε := by
    rw [_root_.MIPStarRE.QPBT.WinImplications.avg_dlineMismatch_eq_source_interchanged]
    calc
      _ ≤ _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.MIPStarRE.QPBT.PauliSpace P))
          (_root_.MIPStarRE.QPBT.WinImplications.pauliRejectionAt S.toStrategy (_root_.MIPStarRE.QPBT.WinImplications.pointDlineEdge W)) := by
        apply _root_.LIDT.MIPStarRE.LDT.avgOver_mono
        intro z
        exact _root_.MIPStarRE.QPBT.WinImplications.dlineMismatch_le_rejection_interchanged S W z
      _ ≤ (Fintype.card _root_.MIPStarRE.QPBT.PauliEdge : ℝ) * ε :=
        _root_.MIPStarRE.QPBT.WinImplications.fixedEdgeRejection_le_error S _
  rw [_root_.MIPStarRE.QPBT.linePointDist, _root_.MIPStarRE.QPBT.WinImplications.avgOver_mix]
  rw [_root_.MIPStarRE.QPBT.pauli_edge_card] at ha hd
  norm_num at ha hd
  linarith
