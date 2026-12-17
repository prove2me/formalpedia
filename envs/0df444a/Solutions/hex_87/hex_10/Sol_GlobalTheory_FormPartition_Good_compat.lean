-- Prove2me | solution 1 for GlobalTheory.FormPartition.Good.compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:06:41.897498+00:00
-- url     : https://prove2.me/submissions/b75c39c6-dde2-45b0-9579-0e0a0f45f1c7

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_b0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GluedChartDensityMeasureAddOfCompatibleOn
import Definitions.hex_f8.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeDensityPullbackEqNormSqDetMul
import Definitions.hex_69.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueMeasUnivNeTopOfCompact
import Definitions.hex_f9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormMul
import Definitions.hex_72.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSmoothPartitionUnityHolAtlas
import Definitions.hex_7f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartOverProperClosedEqZero
import Definitions.hex_f7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartitionAndAdditivity
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ENNReal ContDiff
open GlobalTheory.CxForm GlobalTheory.ChartGlue GlobalTheory.LineForm
open GlobalTheory GlobalTheory.FormPartition
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)
variable {A}
namespace GlobalTheory.FormPartition
namespace Good
theorem _root_.solution {r : A.ι → V n → ℝ} (h : Good A r) (i j : A.ι) (y : M) (hi : y ∈ (A.e i).source)
    (hj : y ∈ (A.e j).source) : ENNReal.ofReal (r i (A.e i y)) =
      ENNReal.ofReal (‖transDet (A.e i) (A.e j) y‖ ^ 2) * ENNReal.ofReal (r j (A.e j y)) := by
  rw [h.2 i j y hi hj, ENNReal.ofReal_mul (by positivity)]
end Good
end GlobalTheory.FormPartition
