-- Prove2me | solution 1 for MIPStarRE.QPBT.qubit_operator_distance_b_to_qubit
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-28T01:37:43.645983+00:00
-- url     : https://prove2.me/submissions/b09fef41-add5-4c0e-8586-adde6f7b7cd8

-- Generated proof for MIPStarRE.QPBT.qubit_operator_distance_b_to_qubit.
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
import Definitions.hex_f9.hex_2d.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_Basic
import Definitions.hex_c1.hex_e3.Def_LIDT_MIPStarRE_Quantum_Measurement
import Definitions.hex_60.hex_a0.Def_QPBT_QPBT_Algebra_FieldBasis
import Definitions.hex_c3.hex_a7.Def_QPBT_QPBT_Algebra_LowDegreeCode
import Definitions.hex_90.hex_d1.Def_QPBT_QPBT_Algebra_Pauli
import Definitions.hex_7d.hex_60.Def_QPBT_QPBT_Algebra_PauliTheorems
import Definitions.hex_bd.hex_6e.Def_QPBT_QPBT_Algebra_SelfDualBasisTheorems
import Definitions.hex_7c.hex_cf.Def_QPBT_QPBT_Games_Defs
import Definitions.hex_c6.hex_cd.Def_QPBT_QPBT_State
import Definitions.hex_16.hex_4a.Def_QPBT_QPBT_Test_PauliBasisTest
import Definitions.hex_26.hex_94.Def_QPBT_QPBT_Test_QubitForm
import Definitions.hex_58.hex_a3.Def_QPBT_QPBT_Test_SoundnessDefs
import Mathlib
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Theorems.hex_04.hex_b8.Thm_MIPStarRE_QPBT_pauliProj_reindex_quditQubitLabelEquiv

namespace LIDT.MIPStarRE.LDT
end LIDT.MIPStarRE.LDT
namespace LIDT.MIPStarRE.Quantum
end LIDT.MIPStarRE.Quantum
namespace MIPStarRE.QPBT
end MIPStarRE.QPBT
namespace MIPStarRE.QPBT.BinaryWitnessTransport
end MIPStarRE.QPBT.BinaryWitnessTransport

/- Source helpers from QPBT/Test/QubitForm.lean. -/
/-!
# Qubit form of Pauli basis test soundness

The fixed self-dual normal basis converts the qudit EPR register and generalized
Pauli projectors into qubit coordinates. The conversion uses only the basis
stored in the canonical `FixedFieldModel`.

`PauliSoundnessWitness.toQubit` transports supplied existential data, and the
three `qubit_*_to_qubit` identities preserve its comparison quantities exactly.
These are Lean-only transport results, not soundness existence theorems. This
module derives `pauli_soundness_qubit` from `pauli_soundness` using those identities.
`pauli_soundness` itself is now proved, so the corollary is complete: its
axiom closure is `propext`, `Classical.choice` and `Quot.sound`. The
composition that discharged it is recorded in issue Dengnifer/MIPStarRE-QPBT-bak#614, under the
umbrella issue Dengnifer/MIPStarRE-QPBT-bak#529.

## References

The conversion is blueprint
`lem:pauli-binary`, from
`references/qpbt-paper/04_preliminaries.tex:1163-1208`. The resulting
statement is blueprint `cor:pauli-binary`,
from `references/qpbt-paper/08_classical_and_quantum_low_degree_tests.tex:1450-1491`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT LIDT.MIPStarRE.Quantum

noncomputable section







attribute [instance] _root_.MIPStarRE.QPBT.QubitSoundnessWitness.ιAFintype
  _root_.MIPStarRE.QPBT.QubitSoundnessWitness.ιBFintype _root_.MIPStarRE.QPBT.QubitSoundnessWitness.ιADecidableEq
  _root_.MIPStarRE.QPBT.QubitSoundnessWitness.ιBDecidableEq













namespace BinaryWitnessTransport

/-- Exact forward transport of a generalized Pauli projector to the existing
binary projector. This reorients the shared arbitrary-index calculation
`pauliProj_reindex_quditQubitLabelEquiv` from `lem:pauli-binary`, without a
second Fourier-inversion proof or a soundness hypothesis. -/
theorem pauli_projector_reindex {q : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (F : _root_.MIPStarRE.QPBT.FixedFieldModel q)
    (W : _root_.MIPStarRE.QPBT.PauliKind) (label : ι → F.K) :
    Matrix.reindex (_root_.MIPStarRE.QPBT.quditQubitLabelEquiv F) (_root_.MIPStarRE.QPBT.quditQubitLabelEquiv F) (_root_.MIPStarRE.QPBT.pauliProj W label) =
      _root_.MIPStarRE.QPBT.qubitPauliProj W (_root_.MIPStarRE.QPBT.kappaVec F label) := by
  classical
  have hinverse := _root_.MIPStarRE.QPBT.pauliProj_reindex_quditQubitLabelEquiv F W label
  ext row col
  simpa only [Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Equiv.apply_symm_apply] using
    congrFun (congrFun hinverse ((_root_.MIPStarRE.QPBT.quditQubitLabelEquiv F).symm row))
      ((_root_.MIPStarRE.QPBT.quditQubitLabelEquiv F).symm col)



/-- Simultaneous coordinate transport intertwines matrix action on a state. -/
theorem operator_action_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (equiv : ι ≃ κ) (operator : _root_.LIDT.MIPStarRE.Quantum.Op ι)
    (state : EuclideanSpace ℂ ι) :
    _root_.MIPStarRE.QPBT.applyOperatorToState (Matrix.reindex equiv equiv operator) (_root_.MIPStarRE.QPBT.reindexState equiv state) =
      _root_.MIPStarRE.QPBT.reindexState equiv (_root_.MIPStarRE.QPBT.applyOperatorToState operator state) := by
  ext position
  change (operator.submatrix equiv.symm equiv.symm *ᵥ
      (fun index => state (equiv.symm index))) position =
    (operator *ᵥ (fun index => state index)) (equiv.symm position)
  rw [Matrix.submatrix_mulVec_equiv]
  simp [Function.comp_def]

/-- Simultaneous transport of two operators and their reference state preserves
the norm of their difference applied to that state. -/
theorem operator_error_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (equiv : ι ≃ κ) (left right : _root_.LIDT.MIPStarRE.Quantum.Op ι)
    (state : EuclideanSpace ℂ ι) :
    ‖_root_.MIPStarRE.QPBT.applyOperatorToState (Matrix.reindex equiv equiv left -
        Matrix.reindex equiv equiv right) (_root_.MIPStarRE.QPBT.reindexState equiv state)‖ =
      ‖_root_.MIPStarRE.QPBT.applyOperatorToState (left - right) state‖ := by
  change ‖_root_.MIPStarRE.QPBT.applyOperatorToState (Matrix.reindex equiv equiv (left - right))
    (_root_.MIPStarRE.QPBT.reindexState equiv state)‖ = _
  rw [_root_.MIPStarRE.QPBT.BinaryWitnessTransport.operator_action_reindex, _root_.MIPStarRE.QPBT.reindexState_norm_eq]

/-- The paired EPR vector is invariant under simultaneous computational-basis
relabeling. This uses a permutation, not an arbitrary complex unitary. -/
theorem epr_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] (equiv : ι ≃ κ) :
    _root_.MIPStarRE.QPBT.reindexState (Equiv.prodCongr equiv equiv) (_root_.MIPStarRE.QPBT.eprState ι) = _root_.MIPStarRE.QPBT.eprState κ := by
  ext position
  change (if equiv.symm position.1 = equiv.symm position.2 then
      (Real.sqrt (Fintype.card ι : ℝ) : ℂ)⁻¹ else 0) =
    if position.1 = position.2 then (Real.sqrt (Fintype.card κ : ℝ) : ℂ)⁻¹ else 0
  rw [Fintype.card_congr equiv]
  simp only [Equiv.apply_eq_iff_eq]



/-- Conjugation by a post-composed local coordinate permutation is matrix
reindexing of the original conjugated effect. -/
theorem conjugate_reindex_comp {ι κ ν : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [DecidableEq ν] (equiv : κ ≃ ν)
    (map : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ κ) (operator : _root_.LIDT.MIPStarRE.Quantum.Op ι) :
    _root_.MIPStarRE.QPBT.conjIsometry
        ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ equiv).toLinearIsometry.comp map)
        operator = Matrix.reindex equiv equiv (_root_.MIPStarRE.QPBT.conjIsometry map operator) := by
  ext row col
  rfl





/-- Binary reindexing preserves the auxiliary factor and transports the EPR
factor exactly after the four-factor shuffle into local-player order. -/
theorem ideal_state_reindex (P : _root_.MIPStarRE.QPBT.AdmissibleParams)
    {auxA auxB : Type*} [Fintype auxA] [DecidableEq auxA]
    [Fintype auxB] [DecidableEq auxB] (aux : EuclideanSpace ℂ (auxA × auxB)) :
    _root_.MIPStarRE.QPBT.reindexState (_root_.MIPStarRE.QPBT.BinaryWitnessTransport.jointEquiv P auxA auxB) (_root_.MIPStarRE.QPBT.idealState P aux) = _root_.MIPStarRE.QPBT.idealQubitState P aux := by
  ext position
  exact congrArg (fun state : EuclideanSpace ℂ (_root_.MIPStarRE.QPBT.QubitRegister P × _root_.MIPStarRE.QPBT.QubitRegister P) =>
    aux (position.1.1, position.2.1) * state (position.1.2, position.2.2))
    (_root_.MIPStarRE.QPBT.BinaryWitnessTransport.epr_reindex (_root_.MIPStarRE.QPBT.quditQubitLabelEquiv (ι := _root_.MIPStarRE.QPBT.Cube P.m) P.model))



/-- Forward binary transport of Bob's lifted effect, including the identity
on Alice's entire local register. -/
theorem lifted_effect_b_reindex {P : _root_.MIPStarRE.QPBT.AdmissibleParams} {G : _root_.MIPStarRE.QPBT.Game} (S : _root_.MIPStarRE.QPBT.Strategy G)
    {auxA auxB : Type*} [Fintype auxA] [DecidableEq auxA]
    [Fintype auxB] [DecidableEq auxB]
    (mapB : EuclideanSpace ℂ S.ιB →ₗᵢ[ℂ] EuclideanSpace ℂ (auxB × _root_.MIPStarRE.QPBT.PauliRegister P))
    (operator : _root_.LIDT.MIPStarRE.Quantum.Op S.ιB) :
    Matrix.reindex (_root_.MIPStarRE.QPBT.BinaryWitnessTransport.jointEquiv P auxA auxB) (_root_.MIPStarRE.QPBT.BinaryWitnessTransport.jointEquiv P auxA auxB)
        (_root_.MIPStarRE.QPBT.liftedBEffect S mapB operator) =
      _root_.MIPStarRE.QPBT.liftedQubitBEffect S
        ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
          (_root_.MIPStarRE.QPBT.BinaryWitnessTransport.localEquiv P auxB)).toLinearIsometry.comp mapB) operator := by
  classical
  rw [_root_.MIPStarRE.QPBT.liftedQubitBEffect, _root_.MIPStarRE.QPBT.BinaryWitnessTransport.conjugate_reindex_comp]
  ext row col
  change (if (_root_.MIPStarRE.QPBT.BinaryWitnessTransport.localEquiv P auxA).symm row.1 = (_root_.MIPStarRE.QPBT.BinaryWitnessTransport.localEquiv P auxA).symm col.1 then
      _root_.MIPStarRE.QPBT.conjIsometry mapB operator ((_root_.MIPStarRE.QPBT.BinaryWitnessTransport.localEquiv P auxB).symm row.2)
        ((_root_.MIPStarRE.QPBT.BinaryWitnessTransport.localEquiv P auxB).symm col.2) else 0) =
    (if row.1 = col.1 then 1 else 0) *
      _root_.MIPStarRE.QPBT.conjIsometry mapB operator ((_root_.MIPStarRE.QPBT.BinaryWitnessTransport.localEquiv P auxB).symm row.2)
        ((_root_.MIPStarRE.QPBT.BinaryWitnessTransport.localEquiv P auxB).symm col.2)
  simp only [Equiv.apply_eq_iff_eq, ite_mul, one_mul, zero_mul]



/-- Forward binary transport of the ideal projector on Bob's extracted
register, with the other three tensor factors fixed. -/
theorem ideal_projector_b_reindex (P : _root_.MIPStarRE.QPBT.AdmissibleParams)
    {auxA auxB : Type*} [Fintype auxA] [DecidableEq auxA]
    [Fintype auxB] [DecidableEq auxB] (W : _root_.MIPStarRE.QPBT.PauliKind) (label : _root_.MIPStarRE.QPBT.PauliRegister P) :
    Matrix.reindex (_root_.MIPStarRE.QPBT.BinaryWitnessTransport.jointEquiv P auxA auxB) (_root_.MIPStarRE.QPBT.BinaryWitnessTransport.jointEquiv P auxA auxB)
        (_root_.MIPStarRE.QPBT.pauliProjOnB'' P W label) = _root_.MIPStarRE.QPBT.qubitProjOnB'' P W label := by
  classical
  ext row col
  change (if (_root_.MIPStarRE.QPBT.BinaryWitnessTransport.localEquiv P auxA).symm row.1 = (_root_.MIPStarRE.QPBT.BinaryWitnessTransport.localEquiv P auxA).symm col.1 ∧
      row.2.1 = col.2.1 then
      (Matrix.reindex (_root_.MIPStarRE.QPBT.quditQubitLabelEquiv P.model) (_root_.MIPStarRE.QPBT.quditQubitLabelEquiv P.model)
        (_root_.MIPStarRE.QPBT.pauliProj W label)) row.2.2 col.2.2 else 0) =
    if row.1 = col.1 ∧ row.2.1 = col.2.1 then
      _root_.MIPStarRE.QPBT.qubitPauliProj W (_root_.MIPStarRE.QPBT.kappaVec P.model label) row.2.2 col.2.2 else 0
  rw [_root_.MIPStarRE.QPBT.BinaryWitnessTransport.pauli_projector_reindex]
  simp only [Equiv.apply_eq_iff_eq]

end BinaryWitnessTransport













end

end MIPStarRE.QPBT

/-!
# Qubit form of Pauli basis test soundness

The fixed self-dual normal basis converts the qudit EPR register and generalized
Pauli projectors into qubit coordinates. The conversion uses only the basis
stored in the canonical `FixedFieldModel`.

`PauliSoundnessWitness.toQubit` transports supplied existential data, and the
three `qubit_*_to_qubit` identities preserve its comparison quantities exactly.
These are Lean-only transport results, not soundness existence theorems. This
module derives `pauli_soundness_qubit` from `pauli_soundness` using those identities.
`pauli_soundness` itself is now proved, so the corollary is complete: its
axiom closure is `propext`, `Classical.choice` and `Quot.sound`. The
composition that discharged it is recorded in issue Dengnifer/MIPStarRE-QPBT-bak#614, under the
umbrella issue Dengnifer/MIPStarRE-QPBT-bak#529.

## References

The conversion is blueprint
`lem:pauli-binary`, from
`references/qpbt-paper/04_preliminaries.tex:1163-1208`. The resulting
statement is blueprint `cor:pauli-binary`,
from `references/qpbt-paper/08_classical_and_quantum_low_degree_tests.tex:1450-1491`.
-/



open scoped BigOperators Matrix

open MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT LIDT.MIPStarRE.Quantum









attribute [instance] _root_.MIPStarRE.QPBT.QubitSoundnessWitness.ιAFintype
  _root_.MIPStarRE.QPBT.QubitSoundnessWitness.ιBFintype _root_.MIPStarRE.QPBT.QubitSoundnessWitness.ιADecidableEq
  _root_.MIPStarRE.QPBT.QubitSoundnessWitness.ιBDecidableEq













open MIPStarRE.QPBT.BinaryWitnessTransport

theorem solution
    (P : _root_.MIPStarRE.QPBT.AdmissibleParams) (S : _root_.MIPStarRE.QPBT.Strategy (_root_.MIPStarRE.QPBT.pauliBasisTest P))
    (w : _root_.MIPStarRE.QPBT.PauliSoundnessWitness P S) (W : _root_.MIPStarRE.QPBT.PauliKind) :
    _root_.MIPStarRE.QPBT.qubitOperatorDistanceB P S w.toQubit W = _root_.MIPStarRE.QPBT.rawPauliOperatorDistanceB P S w W := by
  unfold _root_.MIPStarRE.QPBT.qubitOperatorDistanceB _root_.MIPStarRE.QPBT.rawPauliOperatorDistanceB
  refine Finset.sum_congr rfl fun label _ => ?_
  have hnorm := _root_.MIPStarRE.QPBT.BinaryWitnessTransport.operator_error_reindex
    (_root_.MIPStarRE.QPBT.BinaryWitnessTransport.jointEquiv P w.ιA' w.ιB')
    (_root_.MIPStarRE.QPBT.liftedBEffect S w.φB
      ((S.B (_root_.MIPStarRE.QPBT.pauliQuestion P W)).effect (.pauliOutcome label)))
    (_root_.MIPStarRE.QPBT.pauliProjOnB'' P W label) (_root_.MIPStarRE.QPBT.idealState P w.aux)
  rw [_root_.MIPStarRE.QPBT.BinaryWitnessTransport.lifted_effect_b_reindex,
    _root_.MIPStarRE.QPBT.BinaryWitnessTransport.ideal_projector_b_reindex,
    _root_.MIPStarRE.QPBT.BinaryWitnessTransport.ideal_state_reindex] at hnorm
  exact congrArg (fun error : ℝ => error ^ 2) hnorm
