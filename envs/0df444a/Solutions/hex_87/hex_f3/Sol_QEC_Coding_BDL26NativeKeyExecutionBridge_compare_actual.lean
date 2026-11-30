-- Prove2me | solution 1 for QEC.Coding.BDL26NativeKeyExecutionBridge.compare_actual
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T10:06:19.003199+00:00
-- url     : https://prove2.me/submissions/31050a22-34fb-4276-8ce1-56536e770fbd

import Definitions.hex_d3.hex_7d.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_KeyedGeometricExecution
import Definitions.hex_5e.hex_61.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeMasterCandidates
import Definitions.hex_08.hex_04.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeGeometricAvoidance
import Definitions.hex_66.hex_91.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_EventUniverse
import Definitions.hex_23.hex_bc.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeKeyExecutionBridge
import Theorems.hex_56.hex_26.Thm_QEC_Coding_BDL26NativeKeyExecutionBridge_fourKey_actual
import Theorems.hex_bb.hex_39.Thm_QEC_Coding_BDL26NativeTriangleColors_nativeKey_injective
import Theorems.hex_bf.hex_ed.Thm_QEC_Coding_BDL26RandomPerturbation_lexLEQuery_correct


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26NativeKeyExecutionBridge
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26ReplacementEmbedding
open BDL26RandomPerturbation BDL26KeyedGeometric BDL26KeyedGeometricExecution
open QEC.Coding.ProbabilisticConstruction
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open MeasureTheory
open scoped Classical BigOperators ENNReal
namespace QEC.Coding.BDL26NativeKeyExecutionBridge
theorem _root_.solution (S : OddScale) (n : ℕ)
    (J : Vertex (Presentation S n) → Space) (r : ℝ) (a b : LiveRow S n J r) :
    (compareQ S n J r a b).1 = true ↔
      keyPriorityLE (Presentation S n) (NC.nativeKey S n) (NC.nativeKey_injective S n)
        J r (event S n J r a) (event S n J r b) := by
  rw [compareQ,lexLEQuery_correct,fourKey_actual,fourKey_actual]
  rfl
end QEC.Coding.BDL26NativeKeyExecutionBridge
