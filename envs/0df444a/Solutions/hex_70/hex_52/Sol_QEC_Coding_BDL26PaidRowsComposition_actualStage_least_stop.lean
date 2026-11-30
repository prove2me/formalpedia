-- Prove2me | solution 1 for QEC.Coding.BDL26PaidRowsComposition.actualStage_least_stop
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-12T01:42:39.961266+00:00
-- url     : https://prove2.me/submissions/a5fb891a-720d-454a-873b-40ae746e6542

import Definitions.hex_76.hex_29.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_ReplacementMaterialization
import Definitions.hex_77.hex_42.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_IncomingRowsExecution
import Definitions.hex_78.hex_5f.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountableExperimentCost
import Definitions.hex_37.hex_eb.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_PaidRowsComposition
import Theorems.hex_16.hex_74.Thm_QEC_Coding_BDL26PaidRowsComposition_actualStageSelected_eq
import Theorems.hex_85.hex_4d.Thm_QEC_Coding_BDL26PaidRowsComposition_actualStageHalts_iff
import Theorems.hex_89.hex_cc.Thm_QEC_Coding_BDL26PaidRowsComposition_actualStageHaltTime_eq
import Theorems.hex_35.hex_44.Thm_QEC_Coding_BDL26FiniteEmbeddingExperiment_stageSelected_none_iff
import Theorems.hex_74.hex_62.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_active_before_haltTime
import Theorems.hex_90.hex_c5.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_haltTime_spec
import Theorems.hex_17.hex_ec.Thm_QEC_Locality_BGKLSeparatorTree_IsNode_trans
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm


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
    (z : Experiment p N) (h : actualStageHalts p N i z) :
    actualStageSelected p N i (actualStageHaltTime p N i z) z = none ∧
      ∀ time < actualStageHaltTime p N i z, actualStageSelected p N i time z ≠ none := by
  have hh := (actualStageHalts_iff p N i z).mp h
  rw [actualStageHaltTime_eq]
  constructor
  · rw [actualStageSelected_eq]
    apply (stageSelected_none_iff p N i _ z).mpr
    exact haltTime_spec _ _ _ hh
  · intro time ht hn
    have hn' := (stageSelected_none_iff p N i time z).mp
      ((actualStageSelected_eq p N i time z).symm.trans hn)
    obtain ⟨e,he⟩ := active_before_haltTime _ _ _ hh time ht
    rw [hn'] at he
    cases he
end QEC.Coding.BDL26PaidRowsComposition
