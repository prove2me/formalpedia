-- Prove2me | solution 1 for QEC.Coding.BDL26NativeGeometricExecution.choice_original
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T10:55:15.949204+00:00
-- url     : https://prove2.me/submissions/4f20d008-d78e-4bf8-891c-8769dfd71d10

import Definitions.hex_23.hex_bc.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeKeyExecutionBridge
import Definitions.hex_97.hex_91.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeGeometricExecution
import Theorems.hex_48.hex_ce.Thm_QEC_Coding_BDL26NativeGeometricExecution_scan_rows
import Theorems.hex_16.hex_f3.Thm_QEC_Coding_BDL26NativeGeometricExecution_prefix_rows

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
theorem _root_.solution (S : OddScale) (n : ℕ) (J : Vertex (Presentation S n) → Space)
    {r : ℝ} (hr : 0 ≤ r) (lambda : ℝ) (K : ℕ) (T : OriginalTable S n) (m : ℕ) :
    (choice S n J hr lambda K (SR.encodeSamples S n T) m).map (event S n J r) =
      selected (X := fun _ : Vertex (Presentation S n) => Space) (U S n J r) (B S n J r lambda K) T m := by
  unfold choice
  rw [prefix_rows]
  exact scan_rows S n J hr lambda K T _
end QEC.Coding.BDL26NativeGeometricExecution
