-- Prove2me | solution 1 for GlobalTheory.GaugeConst.continuous_expJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:40:20.720509+00:00
-- url     : https://prove2.me/submissions/591d7644-5310-4f06-a30f-a7d6c58e2e7a

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_ac.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousMatExp
import Definitions.hex_ea.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLimitOfChart
import Theorems.hex_0d.hex_f4.Thm_GlobalTheory_UpqExpChart_continuous_matExp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open scoped InnerProductSpace
open Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.GaugeConst
variable {n : ℕ}
namespace GlobalTheory.GaugeConst
theorem _root_.solution (ε : Fin n → Bool) : Continuous (expJ ε) := by
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
  · exact UpqExpChart.continuous_matExp.comp continuous_subtype_val
  · exact UpqExpChart.continuous_matExp.comp continuous_subtype_val.neg
end GlobalTheory.GaugeConst
