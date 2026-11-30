-- Prove2me | solution 1 for LIDT.MIPStarRE.LDT.MakingMeasurementsProjective.qSDD_rightPlaced_zeroProjSubMeas_le_one
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-27T15:14:57.285061+00:00
-- url     : https://prove2.me/submissions/6b1665e9-08d6-489e-b1b2-fba11f3ddf18

-- Generated proof for MIPStarRE.LDT.MakingMeasurementsProjective.qSDD_rightPlaced_zeroProjSubMeas_le_one.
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
import Definitions.hex_ff.hex_c2.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Defs
import Definitions.hex_70.hex_3f.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Projectivization
import Definitions.hex_1f.hex_95.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Statements
import Definitions.hex_a8.hex_86.Def_LIDT_MIPStarRE_LDT_Preliminaries_BipartiteSelfConsistency_Completion
import Definitions.hex_63.hex_90.Def_LIDT_MIPStarRE_LDT_Preliminaries_BipartiteSelfConsistency_Core
import Definitions.hex_c1.hex_04.Def_LIDT_MIPStarRE_LDT_Preliminaries_CauchySchwarz
import Definitions.hex_42.hex_ac.Def_LIDT_MIPStarRE_LDT_Preliminaries_ComparisonCore
import Definitions.hex_17.hex_74.Def_LIDT_MIPStarRE_LDT_Preliminaries_Defs
import Definitions.hex_bd.hex_d1.Def_LIDT_MIPStarRE_LDT_Preliminaries_DistanceBounds
import Definitions.hex_fc.hex_e5.Def_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichMain_Completeness
import Definitions.hex_b3.hex_e5.Def_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichPrep_ApproxDelta
import Definitions.hex_ad.hex_e7.Def_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichPrep_Core
import Definitions.hex_21.hex_d5.Def_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichPrep_InnerProduct
import Definitions.hex_37.hex_a2.Def_LIDT_MIPStarRE_LDT_Tactic_QuantumNonneg
import Definitions.hex_cc.hex_12.Def_LIDT_MIPStarRE_LDT_Test_Defs
import Definitions.hex_8a.hex_1f.Def_LIDT_MIPStarRE_LDT_Test_StrategyCore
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

namespace LIDT.MIPStarRE.LDT.Preliminaries
end LIDT.MIPStarRE.LDT.Preliminaries

namespace LIDT

end LIDT

open LIDT
/-!
# Section 5 — Rounding To Projectors Core

Internal lemmas for the orthogonalization and rounding-to-projectors chain.

This file extracts the consistency-to-almost-projective and spectral/rounding
steps so that `QXPLayer.lean` can depend on them without importing the full
Section 5 theorem file.

## References

- `references/ldt-paper/orthonormalization.tex`
- `blueprint/src/chapter/ch04_projective.tex`
-/

@[expose] public section

open scoped BigOperators MatrixOrder _root_.Matrix ComplexOrder

open LIDT.MIPStarRE.LDT.MakingMeasurementsProjective

open MIPStarRE.LDT

/-! ### Orthonormalization helper lemmas -/















/-
The consistency defect of `(A,B)` controls the strong self-consistency defect
of the left-placed version of `A`. The Cauchy–Schwarz chain and tensor
hermitian identities have been factored out above, so the main proof is now a
straightforward combination of those helpers.
-/

theorem solution {Outcome : Type*}
    {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype Outcome]
    (ψ : _root_.LIDT.MIPStarRE.LDT.QuantumState (ιA × ιB)) (hψ : ψ.IsNormalized)
    (A : _root_.LIDT.MIPStarRE.LDT.SubMeas Outcome ιB) :
    _root_.LIDT.MIPStarRE.LDT.qSDD ψ (_root_.LIDT.MIPStarRE.LDT.rightPlacedSubMeas (ιA := ιA) A)
      (_root_.LIDT.MIPStarRE.LDT.rightPlacedSubMeas (ιA := ιA)
        (_root_.LIDT.MIPStarRE.LDT.MakingMeasurementsProjective.zeroProjSubMeas (Outcome := Outcome) (ι := ιB)).toSubMeas) ≤ 1 := by
  have hq :
      _root_.LIDT.MIPStarRE.LDT.qSDD ψ (_root_.LIDT.MIPStarRE.LDT.rightPlacedSubMeas (ιA := ιA) A)
          (_root_.LIDT.MIPStarRE.LDT.rightPlacedSubMeas (ιA := ιA)
            (_root_.LIDT.MIPStarRE.LDT.MakingMeasurementsProjective.zeroProjSubMeas (Outcome := Outcome) (ι := ιB)).toSubMeas) =
        ∑ a : Outcome,
          _root_.LIDT.MIPStarRE.LDT.ev ψ (((_root_.LIDT.MIPStarRE.LDT.rightPlacedSubMeas (ιA := ιA) A).outcome a) *
            ((_root_.LIDT.MIPStarRE.LDT.rightPlacedSubMeas (ιA := ιA) A).outcome a)) := by
    unfold _root_.LIDT.MIPStarRE.LDT.qSDD _root_.LIDT.MIPStarRE.LDT.qSDDCore
    refine Finset.sum_congr rfl ?_
    intro a _
    let Z : _root_.LIDT.MIPStarRE.Quantum.Op (ιA × ιB) := (_root_.LIDT.MIPStarRE.LDT.rightPlacedSubMeas (ιA := ιA) A).outcome a
    have hzero :
        (_root_.LIDT.MIPStarRE.LDT.rightPlacedSubMeas (ιA := ιA)
          (_root_.LIDT.MIPStarRE.LDT.MakingMeasurementsProjective.zeroProjSubMeas (Outcome := Outcome) (ι := ιB)).toSubMeas).outcome a = 0 := by
      ext i j
      rcases i with ⟨i₁, i₂⟩
      rcases j with ⟨j₁, j₂⟩
      by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂ <;>
        simp [_root_.LIDT.MIPStarRE.LDT.MakingMeasurementsProjective.zeroProjSubMeas, _root_.LIDT.MIPStarRE.LDT.rightPlacedSubMeas, _root_.LIDT.MIPStarRE.LDT.rightTensor, h₁, h₂]
    calc
      _root_.LIDT.MIPStarRE.LDT.ev ψ
          ((Z -
              (_root_.LIDT.MIPStarRE.LDT.rightPlacedSubMeas (ιA := ιA)
                (_root_.LIDT.MIPStarRE.LDT.MakingMeasurementsProjective.zeroProjSubMeas (Outcome := Outcome) (ι := ιB)).toSubMeas).outcome a)ᴴ *
            (Z - (_root_.LIDT.MIPStarRE.LDT.rightPlacedSubMeas (ιA := ιA)
              (_root_.LIDT.MIPStarRE.LDT.MakingMeasurementsProjective.zeroProjSubMeas (Outcome := Outcome) (ι := ιB)).toSubMeas).outcome a))
        = _root_.LIDT.MIPStarRE.LDT.ev ψ (Zᴴ * Z) := by
            rw [hzero]
            simp
      _ = _root_.LIDT.MIPStarRE.LDT.ev ψ (Z * Z) := by
            rw [_root_.LIDT.MIPStarRE.LDT.SubMeas.outcome_hermitian (_root_.LIDT.MIPStarRE.LDT.rightPlacedSubMeas (ιA := ιA) A) a]
      _ = _root_.LIDT.MIPStarRE.LDT.ev ψ (((_root_.LIDT.MIPStarRE.LDT.rightPlacedSubMeas (ιA := ιA) A).outcome a) *
            ((_root_.LIDT.MIPStarRE.LDT.rightPlacedSubMeas (ιA := ιA) A).outcome a)) := by
            rfl
  rw [hq]
  simpa using
    _root_.LIDT.MIPStarRE.LDT.Preliminaries.subMeas_diagMass_le_one ψ hψ
      (_root_.LIDT.MIPStarRE.LDT.rightPlacedSubMeas (ιA := ιA) A)
