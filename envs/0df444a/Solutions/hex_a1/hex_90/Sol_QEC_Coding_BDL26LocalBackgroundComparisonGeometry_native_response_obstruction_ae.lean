-- Prove2me | solution 1 for QEC.Coding.BDL26LocalBackgroundComparisonGeometry.native_response_obstruction_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T15:48:37.281865+00:00
-- url     : https://prove2.me/submissions/8650abfb-69a4-4225-8044-d3968f692119

import Definitions.hex_54.hex_84.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_QubitBallBounds
import Definitions.hex_e4.hex_ce.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeFiniteComposition
import Definitions.hex_c7.hex_28.Def_QEC_Coding_FiniteAlternatingConstruction_LocalBackgroundComparisonDepth
import Definitions.hex_9e.hex_2f.Def_QEC_Coding_FiniteAlternatingConstruction_LocalBackgroundComparisonGeometry
import Theorems.hex_a6.hex_95.Thm_QEC_Coding_BDL26LocalBackgroundComparisonGeometry_native_response_obstruction
import Theorems.hex_6d.hex_cf.Thm_QEC_Coding_BDL26FiniteEmbeddingExperiment_finiteSuccess_ae
import Theorems.hex_75.hex_eb.Thm_QEC_Coding_BDL26NativeFiniteComposition_finiteSuccess_ae


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26LocalBackgroundComparisonGeometry
open Classical MeasureTheory ProbabilityTheory
open MultiscaleDecoder BDL26IndexedDecoder BDL26FiniteTannerSquare BDL26DecodingGraph
open BDL26HistorySyndromeSensitivity BDL26HistoryErrorTelescoping
open BDL26LocalBackgroundComparisonResponse BDL26LocalBackgroundComparisonDepth
open BDL26RandomPerturbation BDL26RandomPhysicalLocality BDL26QubitBallBounds
open QEC.Coding.ProbabilisticConstruction.SphericalCap
namespace QEC.Coding.BDL26LocalBackgroundComparisonGeometry
theorem _root_.solution {L : ℝ} (p : GeometricParameters L)
    (large : 33 ≤ (perturbationOddScale p).ell) (R : ℝ) :
    ∃ (g : W (perturbationOddScale p) (budgetDepth (ballBudget p.t R)))
      (q : Q (perturbationOddScale p) (budgetDepth (ballBudget p.t R))),
      g ≠ 0 ∧ canonicalBasisWord (F:=BDL26Field) q ≠
        (0 : W (perturbationOddScale p) (budgetDepth (ballBudget p.t R))) ∧
      ∀ᵐ z ∂BDL26NativeFiniteComposition.experimentLaw p (responseLevel p.t R),
        ∀ (center : Space) (A : Finset (Q (perturbationOddScale p) (budgetDepth (ballBudget p.t R)))),
          (∀ u ∈ hammingSupport (backgroundRestriction (perturbationOddScale p) (budgetDepth (ballBudget p.t R)) g A),
            dist (BDL26NativeFiniteComposition.history p (responseLevel p.t R) z
              (Fin.last (responseLevel p.t R)) (.q u)) center ≤ R) →
          ChangesDefect (perturbationOddScale p) (budgetDepth (ballBudget p.t R)) g q A := by
  obtain ⟨g,q,heavy,nonzero,flip,bad,all⟩ := native_response_obstruction p large R
  refine ⟨g,q,nonzero,flip,?_⟩
  filter_upwards [BDL26NativeFiniteComposition.finiteSuccess_ae p (responseLevel p.t R)] with z success
  exact all z success
end QEC.Coding.BDL26LocalBackgroundComparisonGeometry
