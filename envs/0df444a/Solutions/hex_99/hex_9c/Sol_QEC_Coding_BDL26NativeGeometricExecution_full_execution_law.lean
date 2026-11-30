-- Prove2me | solution 1 for QEC.Coding.BDL26NativeGeometricExecution.full_execution_law
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-12T02:33:15.5066+00:00
-- url     : https://prove2.me/submissions/c572604e-bd69-4a21-b317-f82db1e71612

import Definitions.hex_23.hex_bc.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeKeyExecutionBridge
import Definitions.hex_97.hex_91.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeGeometricExecution
import Theorems.hex_5b.hex_45.Thm_QEC_Coding_BDL26NativeGeometricExecution_observation_decoded
import Theorems.hex_75.hex_17.Thm_QEC_Coding_BDL26NativeGeometricExecution_decoded_table_law
import Theorems.hex_b9.hex_cc.Thm_QEC_Coding_BDL26KeyedGeometric_measurableSet_keyBad
import Theorems.hex_48.hex_24.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_VariableRelabeling_measurable_decodeTable
import Theorems.hex_4e.hex_46.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_VariableRelabeling_measurable_jointObservation


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26NativeGeometricExecution
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26BoundedValence
open BDL26ReplacementEmbedding BDL26TannerLocalRegularity
open BDL26RandomPerturbation BDL26KeyedGeometric BDL26KeyedGeometricExecution
open BDL26NativeKeyExecutionBridge
open QEC.Coding.ProbabilisticConstruction
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open MeasureTheory
open scoped Classical BigOperators ENNReal
namespace QEC.Coding.BDL26NativeGeometricExecution
theorem _root_.solution (S : OddScale) (n : ℕ)
    (J : Vertex (Presentation S n) → Space) {r : ℝ} (hr : 0 ≤ r)
    (lambda : ℝ) (K : ℕ) {L : ℝ} (p : GeometricParameters L) :
    (nativeTableMeasure S n p).map (observation S n J hr lambda K) =
      (tableMeasure (Presentation S n) p).map
        (Resampling.VariableRelabeling.jointObservation (U S n J r) (B S n J r lambda K)) := by
  have hd : Measurable (decodedTable S n) :=
    Resampling.VariableRelabeling.measurable_decodeTable (SR.decode S n)
  rw [← decoded_table_law S n p,Measure.map_map
    (Resampling.VariableRelabeling.measurable_jointObservation _ _
      (measurableSet_keyBad _ _ _ _ _ _ _))
    hd]
  congr 1
  exact funext (observation_decoded S n J hr lambda K)
end QEC.Coding.BDL26NativeGeometricExecution
