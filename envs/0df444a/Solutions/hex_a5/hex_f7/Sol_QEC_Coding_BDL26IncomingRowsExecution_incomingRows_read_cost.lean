-- Prove2me | solution 1 for QEC.Coding.BDL26IncomingRowsExecution.incomingRows_read_cost
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T07:11:30.799114+00:00
-- url     : https://prove2.me/submissions/fc44ae43-3989-4f44-8fee-25963f189218

import Definitions.hex_1a.hex_a3.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_FiniteExperimentCost
import Definitions.hex_51.hex_9c.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountableExperimentGeometry
import Definitions.hex_77.hex_42.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_IncomingRowsExecution
import Theorems.hex_1f.hex_ef.Thm_QEC_Coding_BDL26IncomingRowsExecution_incomingRead_cost_map

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26IncomingRowsExecution
open Classical MeasureTheory
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26ReplacementEmbedding
open BDL26RandomPerturbation BDL26FiniteEmbeddingExperiment
open BDL26BoundedValence BDL26TannerLocalRegularity
open BDL26RandomPhysicalLocality
open QEC.Coding.ProbabilisticConstruction
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open scoped ENNReal BigOperators
attribute [local instance] BDL26RandomPerturbation.countedLabelListMeasurable
  BDL26RandomPerturbation.countedLabelListSingleton
namespace QEC.Coding.BDL26IncomingRowsExecution
theorem _root_.solution (P : TannerSquarePresentation) (J : Vertex P → Space)
    (v : Vertex P) : (incomingRead P (incomingRows P J) v).2=
      (incomingRead P (incomingRows P (fun _ => 0)) v).2 :=
  incomingRead_cost_map P v (vertexInputList P) (fun u => (0,J u)) (fun _ => (0,0))
end QEC.Coding.BDL26IncomingRowsExecution
