-- Prove2me | solution 1 for QEC.Coding.BDL26ReplacementMaterialization.emittedRows_value
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T03:10:39.56258+00:00
-- url     : https://prove2.me/submissions/9e978c11-e925-44b6-a79e-864f00bdddcf

import Definitions.hex_1a.hex_a3.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_FiniteExperimentCost
import Definitions.hex_51.hex_9c.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountableExperimentGeometry
import Definitions.hex_76.hex_29.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_ReplacementMaterialization
import Theorems.hex_9e.hex_de.Thm_QEC_Coding_BDL26RandomPerturbation_actual_emitted_embedding_rows


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26ReplacementMaterialization
open Classical MeasureTheory
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26ReplacementEmbedding
open BDL26RXLocalReplacement BDL26RandomPerturbation BDL26FiniteEmbeddingExperiment
open BDL26RandomPhysicalLocality BDL26BoundedValence BDL26TannerLocalRegularity
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open scoped ENNReal BigOperators
namespace QEC.Coding.BDL26ReplacementMaterialization
theorem _root_.solution {L : ℝ} (p : GeometricParameters L) (n : ℕ)
    (J : StageMaps p n) (T : StageTables p n) :
    emittedRows p n J T = (vertexInputList (StagePresentation p n)).map
      (fun v => (v,perturbationEmbeddingOutput (StagePresentation p n) J p T v)) :=
  actual_emitted_embedding_rows (StagePresentation p n) J p T
end QEC.Coding.BDL26ReplacementMaterialization
