-- Prove2me | solution 1 for QEC.Coding.BDL26PaidRowsComposition.actualStagePerturbed_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T07:59:14.135231+00:00
-- url     : https://prove2.me/submissions/5c2aa997-fe7f-4f45-82f8-41d1f6547c38

import Definitions.hex_76.hex_29.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_ReplacementMaterialization
import Definitions.hex_77.hex_42.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_IncomingRowsExecution
import Definitions.hex_78.hex_5f.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountableExperimentCost
import Definitions.hex_37.hex_eb.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_PaidRowsComposition
import Theorems.hex_20.hex_76.Thm_QEC_Coding_BDL26PaidRowsComposition_stampRowsQuery_canonical
import Theorems.hex_c6.hex_d2.Thm_QEC_Coding_BDL26PaidRowsComposition_inputRows_eq
import Theorems.hex_35.hex_5b.Thm_QEC_Coding_BDL26IncomingRowsExecution_rowExecutionQuery_embedding_rows


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26PaidRowsComposition
open Classical MeasureTheory
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26ReplacementEmbedding
open BDL26RandomPerturbation BDL26FiniteEmbeddingExperiment
open BDL26ReplacementMaterialization BDL26IncomingRowsExecution
open BDL26RandomPhysicalLocality
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open scoped ENNReal BigOperators
namespace QEC.Coding.BDL26PaidRowsComposition
theorem _root_.solution {L : ℝ} (p : GeometricParameters L) (N : ℕ) (i : Fin N)
    (z : Experiment p N) : actualStagePerturbed p N i z = stagePerturbedOutput p N i z := by
  unfold actualStagePerturbed
  rw [inputRows_eq,rowExecutionQuery_embedding_rows,incomingRows_points,
    stampRowsQuery_canonical,incomingRows_points]
  rfl
end QEC.Coding.BDL26PaidRowsComposition
