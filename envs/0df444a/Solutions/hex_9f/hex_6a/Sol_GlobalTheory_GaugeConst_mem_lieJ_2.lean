-- Prove2me | solution 2 for GlobalTheory.GaugeConst.mem_lieJ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:12:05.102996+00:00
-- url     : https://prove2.me/submissions/07b7c4a3-c76b-49ec-884f-1e1b597b84e5

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_ac.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousMatExp
import Definitions.hex_ea.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLimitOfChart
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
theorem solution {ε : Fin n → Bool} {X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ lieJ ε ↔ Xᴴ * Jm ε + Jm ε * X = 0 := by 
  exact Iff.rfl
