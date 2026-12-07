-- Prove2me | solution 2 for GlobalTheory.Published.discreteSeriesSU_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:11:15.676583+00:00
-- url     : https://prove2.me/submissions/dea5a3ef-8570-4095-87d7-69835ccc5cc7

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_e6.hex_1a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesSUIff_172eced74ecd2d8f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Published
open GlobalTheory.DSSU
theorem solution : DiscreteSeriesSU ↔ ∀ n : ℕ, 2 ≤ n → ∀ ε : Fin n → Bool, ClassS ε := by 
  first | exact Iff.rfl | rfl | simp
