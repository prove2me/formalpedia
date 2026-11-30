-- Prove2me | solution 1 for LIDT.MIPStarRE.LDT.Commutativity.fullSliceCommutation_avg_swap_terms
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-27T13:57:21.602721+00:00
-- url     : https://prove2.me/submissions/18d7c66b-2500-4ab3-a267-40e03ffa4f69

-- Generated proof for MIPStarRE.LDT.Commutativity.fullSliceCommutation_avg_swap_terms.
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
import Definitions.hex_fb.hex_39.Def_LIDT_MIPStarRE_LDT_CommutativityPoints_Approximation
import Definitions.hex_b4.hex_4e.Def_LIDT_MIPStarRE_LDT_CommutativityPoints_Defs
import Definitions.hex_69.hex_59.Def_LIDT_MIPStarRE_LDT_Commutativity_Defs_Core
import Definitions.hex_49.hex_44.Def_LIDT_MIPStarRE_LDT_Commutativity_Defs_Normalization
import Definitions.hex_c3.hex_27.Def_LIDT_MIPStarRE_LDT_Commutativity_Defs_Stability
import Definitions.hex_11.hex_e4.Def_LIDT_MIPStarRE_LDT_Commutativity_EvaluatedSliceBounds_PhaseOneThree
import Definitions.hex_0a.hex_2c.Def_LIDT_MIPStarRE_LDT_Commutativity_Scaffold_Core
import Definitions.hex_57.hex_f3.Def_LIDT_MIPStarRE_LDT_Commutativity_Scaffold_Products
import Definitions.hex_03.hex_26.Def_LIDT_MIPStarRE_LDT_Commutativity_ScalarApproximation_Core
import Definitions.hex_d8.hex_a0.Def_LIDT_MIPStarRE_LDT_Commutativity_Transport_Pullback
import Definitions.hex_73.hex_c7.Def_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Defs_Core
import Definitions.hex_a4.hex_6f.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Defs_Core
import Definitions.hex_ff.hex_c2.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Defs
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
import Theorems.hex_12.hex_4c.Thm_LIDT_MIPStarRE_LDT_avgOver_uniform_sum_eq_card_mul_prod

namespace LIDT.MIPStarRE.LDT.Commutativity
end LIDT.MIPStarRE.LDT.Commutativity
namespace LIDT.MIPStarRE.LDT.CommutativityPoints
end LIDT.MIPStarRE.LDT.CommutativityPoints
namespace LIDT.MIPStarRE.LDT.Preliminaries
end LIDT.MIPStarRE.LDT.Preliminaries

namespace LIDT

end LIDT

open LIDT
/-!
# Full-slice averages and index equivalences

Zero-family definition, shared average-reindexing helpers, and averaged scalar
and tensor quantities for the full-slice outcome space, together with
data-reindexing equivalences.

The tensor-form averages are internal to the scalar/tensor comparison recorded
in `docs/decisions/713-scalar-tensor-decision.md`; downstream code should use
the scalar public API.

## References

- `references/ldt-paper/commutativity-G.tex`
- `blueprint/src/chapter/ch08_commutativity.tex`
-/

@[expose] public section

open LIDT.MIPStarRE.LDT.Commutativity

open MIPStarRE.LDT
open MIPStarRE.LDT.ExpansionHypercubeGraph
open MIPStarRE.LDT.CommutativityPoints
open scoped BigOperators MatrixOrder _root_.Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem solution
    (params : _root_.LIDT.MIPStarRE.LDT.Parameters) [_root_.LIDT.MIPStarRE.LDT.FieldModel params.q]
    (strategy : _root_.LIDT.MIPStarRE.LDT.SymStrat params.next ι) (family : _root_.LIDT.MIPStarRE.LDT.IdxPolyFamily params ι) :
    _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.LIDT.MIPStarRE.LDT.Commutativity.FullSliceQuestion params))
        (fun q => ∑ gh : _root_.LIDT.MIPStarRE.LDT.Commutativity.FullSliceOutcome params,
          _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceBABTerm params strategy family q gh) =
      _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.LIDT.MIPStarRE.LDT.Commutativity.FullSliceQuestion params))
        (fun q => ∑ gh : _root_.LIDT.MIPStarRE.LDT.Commutativity.FullSliceOutcome params,
          _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceABATerm params strategy family q gh) ∧
    _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.LIDT.MIPStarRE.LDT.Commutativity.FullSliceQuestion params))
        (fun q => ∑ gh : _root_.LIDT.MIPStarRE.LDT.Commutativity.FullSliceOutcome params,
          _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceBABATerm params strategy family q gh) =
      _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.LIDT.MIPStarRE.LDT.Commutativity.FullSliceQuestion params))
        (fun q => ∑ gh : _root_.LIDT.MIPStarRE.LDT.Commutativity.FullSliceOutcome params,
          _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceABABTerm params strategy family q gh) := by
  let Q := _root_.LIDT.MIPStarRE.LDT.Commutativity.FullSliceQuestion params
  let O := _root_.LIDT.MIPStarRE.LDT.Commutativity.FullSliceOutcome params
  let e : (Q × O) ≃ (Q × O) :=
    { toFun := fun z => ((z.1.2, z.1.1), (z.2.2, z.2.1))
      invFun := fun z => ((z.1.2, z.1.1), (z.2.2, z.2.1))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  have hpairBAB :
      _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (Q × O))
          (fun z => _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceBABTerm params strategy family z.1 z.2) =
        _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (Q × O))
          (fun z => _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceABATerm params strategy family z.1 z.2) := by
    calc
      _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (Q × O))
          (fun z => _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceBABTerm params strategy family z.1 z.2)
        = _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (Q × O))
            (fun z => _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceBABTerm params strategy family (e.symm z).1 (e.symm z).2) := by
              simpa using
                (_root_.LIDT.MIPStarRE.LDT.avgOver_uniform_equiv e
                  (fun z : Q × O => _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceBABTerm params strategy family z.1 z.2))
      _ = _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (Q × O))
            (fun z => _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceABATerm params strategy family z.1 z.2) := by
              apply _root_.LIDT.MIPStarRE.LDT.avgOver_congr
              rintro ⟨⟨x, y⟩, ⟨g, h⟩⟩
              simp [e, _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceBABTerm, _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceABATerm,
                _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceFirstFactor, _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceSecondFactor]
  have hpairBABA :
      _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (Q × O))
          (fun z => _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceBABATerm params strategy family z.1 z.2) =
        _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (Q × O))
          (fun z => _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceABABTerm params strategy family z.1 z.2) := by
    calc
      _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (Q × O))
          (fun z => _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceBABATerm params strategy family z.1 z.2)
        = _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (Q × O))
            (fun z => _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceBABATerm params strategy family (e.symm z).1 (e.symm z).2) := by
              simpa using
                (_root_.LIDT.MIPStarRE.LDT.avgOver_uniform_equiv e
                  (fun z : Q × O => _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceBABATerm params strategy family z.1 z.2))
      _ = _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (Q × O))
            (fun z => _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceABABTerm params strategy family z.1 z.2) := by
              apply _root_.LIDT.MIPStarRE.LDT.avgOver_congr
              rintro ⟨⟨x, y⟩, ⟨g, h⟩⟩
              simp [e, _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceBABATerm, _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceABABTerm,
                _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceFirstFactor, _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceSecondFactor]
  constructor
  · calc
      _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution Q)
          (fun q => ∑ gh : O, _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceBABTerm params strategy family q gh)
        = (Fintype.card O : _root_.LIDT.MIPStarRE.LDT.Error) * _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (Q × O))
            (fun z => _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceBABTerm params strategy family z.1 z.2) := by
              exact _root_.LIDT.MIPStarRE.LDT.avgOver_uniform_sum_eq_card_mul_prod
                (fun q gh => _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceBABTerm params strategy family q gh)
      _ = (Fintype.card O : _root_.LIDT.MIPStarRE.LDT.Error) * _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (Q × O))
            (fun z => _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceABATerm params strategy family z.1 z.2) := by
              rw [hpairBAB]
      _ = _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution Q)
            (fun q => ∑ gh : O, _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceABATerm params strategy family q gh) := by
              symm
              exact _root_.LIDT.MIPStarRE.LDT.avgOver_uniform_sum_eq_card_mul_prod
                (fun q gh => _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceABATerm params strategy family q gh)
  · calc
      _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution Q)
          (fun q => ∑ gh : O, _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceBABATerm params strategy family q gh)
        = (Fintype.card O : _root_.LIDT.MIPStarRE.LDT.Error) * _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (Q × O))
            (fun z => _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceBABATerm params strategy family z.1 z.2) := by
              exact _root_.LIDT.MIPStarRE.LDT.avgOver_uniform_sum_eq_card_mul_prod
                (fun q gh => _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceBABATerm params strategy family q gh)
      _ = (Fintype.card O : _root_.LIDT.MIPStarRE.LDT.Error) * _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (Q × O))
            (fun z => _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceABABTerm params strategy family z.1 z.2) := by
              rw [hpairBABA]
      _ = _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.LIDT.MIPStarRE.LDT.uniformDistribution Q)
            (fun q => ∑ gh : O, _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceABABTerm params strategy family q gh) := by
              symm
              exact _root_.LIDT.MIPStarRE.LDT.avgOver_uniform_sum_eq_card_mul_prod
                (fun q gh => _root_.LIDT.MIPStarRE.LDT.Commutativity.fullSliceABABTerm params strategy family q gh)
