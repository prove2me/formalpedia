-- Prove2me | solution 1 for QEC.Coding.BDL26FiniteEmbeddingExperiment.stageQubits_double
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T02:47:29.253552+00:00
-- url     : https://prove2.me/submissions/cadfeaf1-c0a1-4b7b-ba3c-06cfc34f9f9e

import Definitions.hex_99.hex_be.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_FiniteExperimentGeometry
import Definitions.hex_1c.hex_81.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_ExpectedOperationCost
import Definitions.hex_93.hex_20.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountedCostMeasurability
import Definitions.hex_1a.hex_a3.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_FiniteExperimentCost
import Theorems.hex_0e.hex_d5.Thm_QEC_Coding_BDL26QuantitativeBounds_nextState_qubit_card_lower


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26FiniteEmbeddingExperiment
open Classical MeasureTheory
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26QuantitativeBounds
open BDL26RandomPerturbation BDL26ReplacementEmbedding
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open scoped ENNReal BigOperators
namespace QEC.Coding.BDL26FiniteEmbeddingExperiment
theorem _root_.solution {L : ℝ} (p : GeometricParameters L) (n : ℕ) :
    2 * stageQubits p n ≤ stageQubits p (n+1) :=
  nextState_qubit_card_lower (perturbationOddScale p) n (state (perturbationOddScale p) n)
end QEC.Coding.BDL26FiniteEmbeddingExperiment
