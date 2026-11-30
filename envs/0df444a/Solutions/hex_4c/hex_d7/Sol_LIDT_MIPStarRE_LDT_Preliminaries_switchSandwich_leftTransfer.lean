-- Prove2me | solution 1 for LIDT.MIPStarRE.LDT.Preliminaries.switchSandwich_leftTransfer
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-27T17:30:45.880323+00:00
-- url     : https://prove2.me/submissions/ee0a626e-3ef7-46f0-aeab-2b915c5c9a41

-- Generated proof for MIPStarRE.LDT.Preliminaries.switchSandwich_leftTransfer.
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
import Definitions.hex_42.hex_ac.Def_LIDT_MIPStarRE_LDT_Preliminaries_ComparisonCore
import Definitions.hex_17.hex_74.Def_LIDT_MIPStarRE_LDT_Preliminaries_Defs
import Definitions.hex_bd.hex_d1.Def_LIDT_MIPStarRE_LDT_Preliminaries_DistanceBounds
import Definitions.hex_ad.hex_e7.Def_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichPrep_Core
import Definitions.hex_21.hex_d5.Def_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichPrep_InnerProduct
import Definitions.hex_37.hex_a2.Def_LIDT_MIPStarRE_LDT_Tactic_QuantumNonneg
import Definitions.hex_cc.hex_12.Def_LIDT_MIPStarRE_LDT_Test_Defs
import Definitions.hex_f9.hex_2d.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_Basic
import Definitions.hex_a0.hex_ba.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_BlockDiagonal
import Definitions.hex_11.hex_64.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_NormalizedTrace
import Definitions.hex_0f.hex_41.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_Order
import Definitions.hex_39.hex_05.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_TracePairing
import Mathlib
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Theorems.hex_77.hex_36.Thm_LIDT_MIPStarRE_LDT_Preliminaries_question_switchSandwich_left_gap
import Theorems.hex_40.hex_67.Thm_LIDT_MIPStarRE_LDT_Preliminaries_question_switchSandwich_middle_gap

namespace LIDT.MIPStarRE.LDT.Preliminaries
end LIDT.MIPStarRE.LDT.Preliminaries

namespace LIDT

end LIDT

open LIDT
/-!
# Switch-sandwich main: left-to-middle transfer

The left-to-middle transfer estimate used in `prop:switch-sandwich`, bounding
the gap between the left and middle expressions via the Cauchy–Schwarz-based
gap bounds.

## References

- `references/ldt-paper/preliminaries.tex`, `prop:switch-sandwich`
- `blueprint/src/chapter/ch03_preliminaries.tex`
-/

@[expose] public section

open scoped BigOperators MatrixOrder _root_.Matrix ComplexOrder

open LIDT.MIPStarRE.LDT.Preliminaries

open MIPStarRE.LDT

theorem solution
    {Question Outcome : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Outcome]
    (ψ : _root_.LIDT.MIPStarRE.LDT.QuantumState (ι × ι)) (𝒟 : _root_.LIDT.MIPStarRE.LDT.Distribution Question)
    (hψ : ψ.IsNormalized)
    (h𝒟 : ∑ q ∈ 𝒟.support, 𝒟.weight q ≤ 1)
    (A : _root_.LIDT.MIPStarRE.LDT.IdxProjSubMeas Question Outcome ι)
    (B : _root_.LIDT.MIPStarRE.Quantum.Op ι) (hB : _root_.LIDT.MIPStarRE.LDT.Preliminaries.OpBounded01 B)
    (δ : _root_.LIDT.MIPStarRE.LDT.Error) :
    _root_.LIDT.MIPStarRE.LDT.Preliminaries.BipartiteSDDRel ψ 𝒟
      (_root_.LIDT.MIPStarRE.LDT.IdxProjSubMeas.toIdxSubMeas A)
      (_root_.LIDT.MIPStarRE.LDT.IdxProjSubMeas.toIdxSubMeas A) δ →
    |_root_.LIDT.MIPStarRE.LDT.Preliminaries.leftSandwichExpectation ψ 𝒟 A B -
      _root_.LIDT.MIPStarRE.LDT.Preliminaries.middleSandwichExpectation ψ 𝒟 A B| ≤
      2 * Real.sqrt δ := by
  intro happrox
  let inter : _root_.LIDT.MIPStarRE.LDT.Error :=
    _root_.LIDT.MIPStarRE.LDT.avgOver 𝒟 fun q =>
      ∑ a, _root_.LIDT.MIPStarRE.LDT.ev ψ
        (_root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) ((A q).outcome a) *
          _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) B *
          _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) ((A q).outcome a))
  have hδ :
      _root_.LIDT.MIPStarRE.LDT.avgOver 𝒟
        (fun q =>
          _root_.LIDT.MIPStarRE.LDT.qSDD ψ ((A q).toSubMeas.liftLeft) ((A q).toSubMeas.liftRight)) ≤ δ := by
    simpa [_root_.LIDT.MIPStarRE.LDT.Preliminaries.BipartiteSDDRel, _root_.LIDT.MIPStarRE.LDT.sddError, _root_.LIDT.MIPStarRE.LDT.IdxProjSubMeas.toIdxSubMeas, _root_.LIDT.MIPStarRE.LDT.IdxSubMeas.liftLeft,
      _root_.LIDT.MIPStarRE.LDT.IdxSubMeas.liftRight, _root_.LIDT.MIPStarRE.LDT.SubMeas.liftLeft, _root_.LIDT.MIPStarRE.LDT.SubMeas.liftRight] using
      happrox.leftRightSquaredDistanceBound
  have hleft_gap :
      |_root_.LIDT.MIPStarRE.LDT.Preliminaries.leftSandwichExpectation ψ 𝒟 A B - inter| ≤ Real.sqrt δ := by
    calc
      |_root_.LIDT.MIPStarRE.LDT.Preliminaries.leftSandwichExpectation ψ 𝒟 A B - inter|
        = |_root_.LIDT.MIPStarRE.LDT.avgOver 𝒟 (fun q =>
            (∑ a, _root_.LIDT.MIPStarRE.LDT.ev ψ
              (_root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) ((A q).outcome a) *
                _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) B *
                _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) ((A q).outcome a))) -
            ∑ a, _root_.LIDT.MIPStarRE.LDT.ev ψ
              (_root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) ((A q).outcome a) *
                _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) B *
                _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) ((A q).outcome a)))| := by
              simp [_root_.LIDT.MIPStarRE.LDT.Preliminaries.leftSandwichExpectation, inter, _root_.LIDT.MIPStarRE.LDT.avgOver, Finset.sum_sub_distrib, mul_sub]
      _ ≤
          Real.sqrt
            (_root_.LIDT.MIPStarRE.LDT.avgOver 𝒟
              (fun q =>
                _root_.LIDT.MIPStarRE.LDT.qSDD ψ ((A q).toSubMeas.liftLeft) ((A q).toSubMeas.liftRight))) := by
            exact
              _root_.LIDT.MIPStarRE.LDT.Preliminaries.avgOver_abs_le_sqrt_of_pointwise 𝒟
                (fun q =>
                  (∑ a, _root_.LIDT.MIPStarRE.LDT.ev ψ
                    (_root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) ((A q).outcome a) *
                      _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) B *
                      _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) ((A q).outcome a))) -
                  ∑ a, _root_.LIDT.MIPStarRE.LDT.ev ψ
                    (_root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) ((A q).outcome a) *
                      _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) B *
                      _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) ((A q).outcome a)))
                (fun q =>
                  _root_.LIDT.MIPStarRE.LDT.qSDD ψ ((A q).toSubMeas.liftLeft) ((A q).toSubMeas.liftRight))
                (fun q => by
                  simpa using
                    _root_.LIDT.MIPStarRE.LDT.Preliminaries.question_switchSandwich_left_gap ψ hψ (A q) B hB)
                (fun q => _root_.LIDT.MIPStarRE.LDT.qSDD_nonneg ψ ((A q).toSubMeas.liftLeft) ((A q).toSubMeas.liftRight))
                h𝒟
      _ ≤ Real.sqrt δ := by
            exact Real.sqrt_le_sqrt hδ
  have hmiddle_gap :
      |inter - _root_.LIDT.MIPStarRE.LDT.Preliminaries.middleSandwichExpectation ψ 𝒟 A B| ≤ Real.sqrt δ := by
    calc
      |inter - _root_.LIDT.MIPStarRE.LDT.Preliminaries.middleSandwichExpectation ψ 𝒟 A B|
        = |_root_.LIDT.MIPStarRE.LDT.avgOver 𝒟 (fun q =>
            (∑ a, _root_.LIDT.MIPStarRE.LDT.ev ψ
              (_root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) ((A q).outcome a) *
                _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) B *
                _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) ((A q).outcome a))) -
            ∑ a, _root_.LIDT.MIPStarRE.LDT.ev ψ
              (_root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) B *
                _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) ((A q).outcome a)))| := by
              simp [_root_.LIDT.MIPStarRE.LDT.Preliminaries.middleSandwichExpectation, inter, _root_.LIDT.MIPStarRE.LDT.avgOver, Finset.sum_sub_distrib, mul_sub]
      _ ≤
          Real.sqrt
            (_root_.LIDT.MIPStarRE.LDT.avgOver 𝒟
              (fun q =>
                _root_.LIDT.MIPStarRE.LDT.qSDD ψ ((A q).toSubMeas.liftLeft) ((A q).toSubMeas.liftRight))) := by
            exact
              _root_.LIDT.MIPStarRE.LDT.Preliminaries.avgOver_abs_le_sqrt_of_pointwise 𝒟
                (fun q =>
                  (∑ a, _root_.LIDT.MIPStarRE.LDT.ev ψ
                    (_root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) ((A q).outcome a) *
                      _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) B *
                      _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) ((A q).outcome a))) -
                  ∑ a, _root_.LIDT.MIPStarRE.LDT.ev ψ
                    (_root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) B *
                      _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) ((A q).outcome a)))
                (fun q =>
                  _root_.LIDT.MIPStarRE.LDT.qSDD ψ ((A q).toSubMeas.liftLeft) ((A q).toSubMeas.liftRight))
                (fun q => by
                  simpa using
                    _root_.LIDT.MIPStarRE.LDT.Preliminaries.question_switchSandwich_middle_gap ψ hψ (A q) B hB)
                (fun q => _root_.LIDT.MIPStarRE.LDT.qSDD_nonneg ψ ((A q).toSubMeas.liftLeft) ((A q).toSubMeas.liftRight))
                h𝒟
      _ ≤ Real.sqrt δ := by
            exact Real.sqrt_le_sqrt hδ
  calc
    |_root_.LIDT.MIPStarRE.LDT.Preliminaries.leftSandwichExpectation ψ 𝒟 A B - _root_.LIDT.MIPStarRE.LDT.Preliminaries.middleSandwichExpectation ψ 𝒟 A B|
      ≤
        |_root_.LIDT.MIPStarRE.LDT.Preliminaries.leftSandwichExpectation ψ 𝒟 A B - inter| +
          |inter - _root_.LIDT.MIPStarRE.LDT.Preliminaries.middleSandwichExpectation ψ 𝒟 A B| := by
            exact
              abs_sub_le
                (_root_.LIDT.MIPStarRE.LDT.Preliminaries.leftSandwichExpectation ψ 𝒟 A B)
                inter
                (_root_.LIDT.MIPStarRE.LDT.Preliminaries.middleSandwichExpectation ψ 𝒟 A B)
    _ ≤ Real.sqrt δ + Real.sqrt δ := add_le_add hleft_gap hmiddle_gap
    _ = 2 * Real.sqrt δ := by ring
