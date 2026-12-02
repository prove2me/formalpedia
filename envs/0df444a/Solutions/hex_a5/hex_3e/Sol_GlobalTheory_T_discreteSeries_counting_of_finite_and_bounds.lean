-- Prove2me | solution 1 for GlobalTheory.T.discreteSeries_counting_of_finite_and_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:14:38.009837+00:00
-- url     : https://prove2.me/submissions/4160f50e-28d6-40a2-ad36-8e315c6b35e2

import Mathlib
import Definitions.hex_b9.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesCountingOfFiniteAndBounds
import Definitions.hex_3d.hex_8b.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_RowsFinC
import Definitions.hex_2e.hex_c4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_CuspFrame
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_d0.hex_f0.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_PointwiseKernelBound
import Definitions.hex_eb.hex_af.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_NearNonzeroTerms
import Definitions.hex_6c.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_FarTermSum
import Definitions.hex_31.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_RareFlags
import Definitions.hex_9f.hex_af.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_DeepSetBound
import Definitions.hex_1e.hex_17.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_DefiniteFiniteCount
import Definitions.hex_fa.hex_10.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_LatticeCountingTheorem
import Definitions.hex_b2.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesCountingOfFiniteAndBoundsStatement
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_83.hex_a3.Thm_GlobalTheory_CountSum_countingTheorem_of_finite_of_bounds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : (∀ (B : RowsAut) (Cg : ℝ) (n₀ : ℕ) (d : InfinitePlace B.I.F → ℝ) (p q : ℕ) (b : ℝ), 8 ≤ n₀ → CountHyp B Cg n₀ d p q b → FiniteDimensional ℂ (B.I.eHom B.σs B.μf B.fund B.R B.Re)) → GlobalTheory.FlagMeas.FlagMeasureBound → GlobalTheory.Deep.PtBound → GlobalTheory.IndefiniteRowSideFullHecke.NearNonzeroTerms.NearModerate → GlobalTheory.IndefiniteRowSideFullHecke.FarTermsModerate.FarModerate → GlobalTheory.IndefiniteRowSideFullHecke.RareFlags.FlagRare → GlobalTheory.IndefiniteRowSideFullHecke.DeepSet.DeepBound → GlobalTheory.IndefiniteRowSideFullHecke.LatticeCountingTheorem.CountingTheorem := by
  first | exact @GlobalTheory.CountSum.countingTheorem_of_finite_of_bounds | exact GlobalTheory.CountSum.countingTheorem_of_finite_of_bounds | (intros; apply GlobalTheory.CountSum.countingTheorem_of_finite_of_bounds <;> assumption)
end _root_.GlobalTheory.T
