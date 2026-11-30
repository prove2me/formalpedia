-- Prove2me | solution 1 for LIDT.MIPStarRE.LDT.Pasting.leftTensor_rightTensor_sum_adjoint_mul_le_one
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-27T16:12:51.443406+00:00
-- url     : https://prove2.me/submissions/e7d40f8b-865a-4064-a240-4f99a51bd321

-- Generated proof for MIPStarRE.LDT.Pasting.leftTensor_rightTensor_sum_adjoint_mul_le_one.
import Definitions.hex_34.hex_ec.Def_LIDT_MIPStarRE_LDT_Basic_AxisParallelLine
import Definitions.hex_2e.hex_d7.Def_LIDT_MIPStarRE_LDT_Basic_DiagonalLine
import Definitions.hex_b8.hex_85.Def_LIDT_MIPStarRE_LDT_Basic_Distribution
import Definitions.hex_20.hex_c0.Def_LIDT_MIPStarRE_LDT_Basic_DistributionAvg
import Definitions.hex_6a.hex_59.Def_LIDT_MIPStarRE_LDT_Basic_DistributionUniformSums
import Definitions.hex_aa.hex_44.Def_LIDT_MIPStarRE_LDT_Basic_LinePolynomialEmbedding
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
import Definitions.hex_fb.hex_39.Def_LIDT_MIPStarRE_LDT_CommutativityPoints_Approximation
import Definitions.hex_b4.hex_4e.Def_LIDT_MIPStarRE_LDT_CommutativityPoints_Defs
import Definitions.hex_ef.hex_38.Def_LIDT_MIPStarRE_LDT_CommutativityPoints_SharedHelpers_SharedLine
import Definitions.hex_69.hex_59.Def_LIDT_MIPStarRE_LDT_Commutativity_Defs_Core
import Definitions.hex_49.hex_44.Def_LIDT_MIPStarRE_LDT_Commutativity_Defs_Normalization
import Definitions.hex_c3.hex_27.Def_LIDT_MIPStarRE_LDT_Commutativity_Defs_Stability
import Definitions.hex_11.hex_e4.Def_LIDT_MIPStarRE_LDT_Commutativity_EvaluatedSliceBounds_PhaseOneThree
import Definitions.hex_bf.hex_96.Def_LIDT_MIPStarRE_LDT_Commutativity_GCommStability_Scalar_First
import Definitions.hex_ae.hex_40.Def_LIDT_MIPStarRE_LDT_Commutativity_GCommStability_Scalar_RawSecond
import Definitions.hex_5e.hex_c2.Def_LIDT_MIPStarRE_LDT_Commutativity_Main_Auxiliary_HEvalTransport
import Definitions.hex_d3.hex_ea.Def_LIDT_MIPStarRE_LDT_Commutativity_Main_Auxiliary_ScalarMarginalization
import Definitions.hex_0a.hex_2c.Def_LIDT_MIPStarRE_LDT_Commutativity_Scaffold_Core
import Definitions.hex_57.hex_f3.Def_LIDT_MIPStarRE_LDT_Commutativity_Scaffold_Products
import Definitions.hex_03.hex_26.Def_LIDT_MIPStarRE_LDT_Commutativity_ScalarApproximation_Core
import Definitions.hex_e5.hex_6c.Def_LIDT_MIPStarRE_LDT_Commutativity_ScalarApproximation_PaperChainPhaseFive
import Definitions.hex_f4.hex_17.Def_LIDT_MIPStarRE_LDT_Commutativity_ScalarApproximation_ProcessedG_MainChain
import Definitions.hex_24.hex_76.Def_LIDT_MIPStarRE_LDT_Commutativity_ScalarApproximation_ProcessedG_PhaseTwo
import Definitions.hex_46.hex_e3.Def_LIDT_MIPStarRE_LDT_Commutativity_Transport_FullSlice_Averages
import Definitions.hex_49.hex_9f.Def_LIDT_MIPStarRE_LDT_Commutativity_Transport_FullSlice_Machinery_Marginalization_Core
import Definitions.hex_ca.hex_a2.Def_LIDT_MIPStarRE_LDT_Commutativity_Transport_FullSlice_Machinery_Marginalization_Y
import Definitions.hex_c4.hex_92.Def_LIDT_MIPStarRE_LDT_Commutativity_Transport_FullSlice_Machinery_Normalization
import Definitions.hex_d8.hex_a0.Def_LIDT_MIPStarRE_LDT_Commutativity_Transport_Pullback
import Definitions.hex_73.hex_c7.Def_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Defs_Core
import Definitions.hex_a4.hex_6f.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Defs_Core
import Definitions.hex_17.hex_b4.Def_LIDT_MIPStarRE_LDT_MainInductionStep_Defs
import Definitions.hex_ff.hex_c2.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Defs
import Definitions.hex_2b.hex_16.Def_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_CommuteGHalfSandwich_Setup_Definitions
import Definitions.hex_d2.hex_59.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Families
import Definitions.hex_15.hex_1b.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Interpolation
import Definitions.hex_d1.hex_c8.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Tuples
import Definitions.hex_34.hex_bf.Def_LIDT_MIPStarRE_LDT_Pasting_Sandwich_GHatSandwich
import Definitions.hex_55.hex_91.Def_LIDT_MIPStarRE_LDT_Pasting_Sandwich_PastedFamilies
import Definitions.hex_a5.hex_68.Def_LIDT_MIPStarRE_LDT_Pasting_Sandwich_Switcheroo
import Definitions.hex_2c.hex_b4.Def_LIDT_MIPStarRE_LDT_Pasting_Statements
import Definitions.hex_21.hex_b8.Def_LIDT_MIPStarRE_LDT_Pasting_SwitcherooContraction_ScalarTerms
import Definitions.hex_06.hex_35.Def_LIDT_MIPStarRE_LDT_Pasting_SwitcherooContraction_Split
import Definitions.hex_9f.hex_99.Def_LIDT_MIPStarRE_LDT_Pasting_SwitcherooSetup_Centers
import Definitions.hex_fb.hex_65.Def_LIDT_MIPStarRE_LDT_Pasting_SwitcherooSetup_Terms
import Definitions.hex_a8.hex_86.Def_LIDT_MIPStarRE_LDT_Preliminaries_BipartiteSelfConsistency_Completion
import Definitions.hex_63.hex_90.Def_LIDT_MIPStarRE_LDT_Preliminaries_BipartiteSelfConsistency_Core
import Definitions.hex_3a.hex_a8.Def_LIDT_MIPStarRE_LDT_Preliminaries_BipartiteSelfConsistency_Local
import Definitions.hex_c1.hex_04.Def_LIDT_MIPStarRE_LDT_Preliminaries_CauchySchwarz
import Definitions.hex_42.hex_ac.Def_LIDT_MIPStarRE_LDT_Preliminaries_ComparisonCore
import Definitions.hex_c7.hex_b2.Def_LIDT_MIPStarRE_LDT_Preliminaries_CompletionTransfer
import Definitions.hex_17.hex_74.Def_LIDT_MIPStarRE_LDT_Preliminaries_Defs
import Definitions.hex_bd.hex_d1.Def_LIDT_MIPStarRE_LDT_Preliminaries_DistanceBounds
import Definitions.hex_55.hex_3e.Def_LIDT_MIPStarRE_LDT_Preliminaries_PolynomialAgreement
import Definitions.hex_f5.hex_c1.Def_LIDT_MIPStarRE_LDT_Preliminaries_Polynomials
import Definitions.hex_6b.hex_95.Def_LIDT_MIPStarRE_LDT_Preliminaries_SelfConsistency_Extensions
import Definitions.hex_fc.hex_e5.Def_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichMain_Completeness
import Definitions.hex_b3.hex_e5.Def_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichPrep_ApproxDelta
import Definitions.hex_ad.hex_e7.Def_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichPrep_Core
import Definitions.hex_21.hex_d5.Def_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichPrep_InnerProduct
import Definitions.hex_37.hex_a2.Def_LIDT_MIPStarRE_LDT_Tactic_QuantumNonneg
import Definitions.hex_cc.hex_12.Def_LIDT_MIPStarRE_LDT_Test_Defs
import Definitions.hex_8a.hex_1f.Def_LIDT_MIPStarRE_LDT_Test_StrategyCore
import Definitions.hex_35.hex_58.Def_LIDT_MIPStarRE_LDT_Test_StrategyFailures
import Definitions.hex_5d.hex_4e.Def_LIDT_MIPStarRE_LDT_Test_StrategyPolynomialFamilies
import Definitions.hex_94.hex_1c.Def_LIDT_MIPStarRE_LDT_Test_StrategyRole_Algebra
import Definitions.hex_d0.hex_76.Def_LIDT_MIPStarRE_LDT_Test_StrategyRole_Core
import Definitions.hex_f9.hex_2d.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_Basic
import Definitions.hex_a0.hex_ba.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_BlockDiagonal
import Definitions.hex_11.hex_64.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_NormalizedTrace
import Definitions.hex_0f.hex_41.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_Order
import Definitions.hex_39.hex_05.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_TracePairing
import Definitions.hex_c1.hex_e3.Def_LIDT_MIPStarRE_Quantum_Measurement
import Mathlib
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.RingTheory.MvPolynomial.Basic

open scoped _root_.Matrix

namespace LIDT.MIPStarRE.LDT
end LIDT.MIPStarRE.LDT
namespace LIDT.MIPStarRE.LDT.Commutativity
end LIDT.MIPStarRE.LDT.Commutativity
namespace LIDT.MIPStarRE.LDT.Commutativity.GCommStability.Scalar
end LIDT.MIPStarRE.LDT.Commutativity.GCommStability.Scalar
namespace LIDT.MIPStarRE.LDT.CommutativityPoints
end LIDT.MIPStarRE.LDT.CommutativityPoints
namespace LIDT.MIPStarRE.LDT.Pasting
end LIDT.MIPStarRE.LDT.Pasting
namespace LIDT.MIPStarRE.LDT.Preliminaries
end LIDT.MIPStarRE.LDT.Preliminaries

namespace LIDT

end LIDT

open LIDT
/-!
# Section 12 pasting: commute G half-sandwich setup — sum bounds

Sum-of-adjoint-products `≤ 1` bounds for the half-product, reverse-half-product,
pair-prefix, and bipartite tensor families. Also contains the error-envelope bound
`commuteGHalfSandwich_error_bound` and its helper `rpow_oneSixteenth_nonneg`.

## References

- `references/ldt-paper/ld-pasting.tex`
- `blueprint/src/chapter/ch09_pasting.tex`
-/

@[expose] public section

open LIDT.MIPStarRE.LDT.Pasting

open MIPStarRE.LDT
open MIPStarRE.LDT.ExpansionHypercubeGraph
open MIPStarRE.LDT.CommutativityPoints
open scoped BigOperators MatrixOrder _root_.Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Half-product sum bounds -/





/-! ### Error-envelope bound -/






/-! ### Pair-prefix and bipartite tensor bounds -/

theorem solution
    {α β : Type*}
    [Fintype α]
    [Fintype β]
    (prefixOp : α → _root_.LIDT.MIPStarRE.Quantum.Op ι)
    (tailOp : β → _root_.LIDT.MIPStarRE.Quantum.Op ι)
    (hprefix : ∑ a : α, (prefixOp a)ᴴ * prefixOp a ≤ 1)
    (htail : ∑ b : β, (tailOp b)ᴴ * tailOp b ≤ 1) :
    ∑ ag : α × β,
        (_root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (prefixOp ag.1) *
            _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (tailOp ag.2))ᴴ *
          (_root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (prefixOp ag.1) *
            _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (tailOp ag.2)) ≤ 1 := by
  classical
  let prefixTerm : α → _root_.LIDT.MIPStarRE.Quantum.Op ι :=
    fun a => (prefixOp a)ᴴ * prefixOp a
  let tailTerm : β → _root_.LIDT.MIPStarRE.Quantum.Op ι :=
    fun b => (tailOp b)ᴴ * tailOp b
  calc
    ∑ ag : α × β,
        (_root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (prefixOp ag.1) *
            _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (tailOp ag.2))ᴴ *
          (_root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (prefixOp ag.1) *
            _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (tailOp ag.2))
      = ∑ a : α, ∑ b : β,
          _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (prefixTerm a) *
            _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (tailTerm b) := by
              rw [← Finset.univ_product_univ, Finset.sum_product]
              refine Finset.sum_congr rfl ?_
              intro a _
              refine Finset.sum_congr rfl ?_
              intro b _
              have hmul :
                  _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (prefixOp a) *
                      _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (tailOp b) =
                    _root_.LIDT.MIPStarRE.LDT.opTensor (prefixOp a) (tailOp b) := by
                rw [_root_.LIDT.MIPStarRE.LDT.leftTensor_mul_rightTensor_eq_opTensor]
              calc
                (_root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (prefixOp a) *
                    _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (tailOp b))ᴴ *
                  (_root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (prefixOp a) *
                    _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (tailOp b))
                  = (_root_.LIDT.MIPStarRE.LDT.opTensor (prefixOp a) (tailOp b))ᴴ *
                      _root_.LIDT.MIPStarRE.LDT.opTensor (prefixOp a) (tailOp b) := by
                        rw [hmul]
                _ = _root_.LIDT.MIPStarRE.LDT.opTensor ((prefixOp a)ᴴ) ((tailOp b)ᴴ) *
                      _root_.LIDT.MIPStarRE.LDT.opTensor (prefixOp a) (tailOp b) := by
                        rw [_root_.LIDT.MIPStarRE.LDT.conjTranspose_opTensor]
                _ = _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (prefixTerm a) *
                      _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (tailTerm b) := by
                        simp [prefixTerm, tailTerm, _root_.LIDT.MIPStarRE.LDT.opTensor_mul]
    _ = ∑ a : α,
          _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (prefixTerm a) *
            _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (∑ b : β, tailTerm b) := by
              refine Finset.sum_congr rfl ?_
              intro a _
              rw [← _root_.LIDT.MIPStarRE.LDT.rightTensor_finset_sum (ι₁ := ι) Finset.univ tailTerm,
                ← Finset.mul_sum]
    _ ≤ ∑ a : α, _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (prefixTerm a) := by
          refine Finset.sum_le_sum ?_
          intro a _
          have hprefix_nonneg : 0 ≤ prefixTerm a := by
            change 0 ≤ star (prefixOp a) * prefixOp a
            exact (CStarAlgebra.nonneg_iff_eq_star_mul_self).2 ⟨prefixOp a, rfl⟩
          calc
            _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (prefixTerm a) *
                _root_.LIDT.MIPStarRE.LDT.rightTensor (ι₁ := ι) (∑ b : β, tailTerm b)
              = _root_.LIDT.MIPStarRE.LDT.opTensor (prefixTerm a) (∑ b : β, tailTerm b) := by
                  rw [_root_.LIDT.MIPStarRE.LDT.leftTensor_mul_rightTensor_eq_opTensor]
            _ ≤ _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (prefixTerm a) := by
                  exact _root_.LIDT.MIPStarRE.LDT.opTensor_le_leftTensor hprefix_nonneg htail
    _ = _root_.LIDT.MIPStarRE.LDT.leftTensor (ι₂ := ι) (∑ a : α, prefixTerm a) := by
          rw [← _root_.LIDT.MIPStarRE.LDT.leftTensor_finset_sum (ι₂ := ι) Finset.univ prefixTerm]
    _ ≤ 1 := by
          exact _root_.LIDT.MIPStarRE.LDT.leftTensor_le_one (ι₂ := ι) (A := _) hprefix
