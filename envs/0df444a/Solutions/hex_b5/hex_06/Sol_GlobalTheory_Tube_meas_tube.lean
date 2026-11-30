-- Prove2me | solution 1 for GlobalTheory.Tube.meas_tube
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:28:57.736687+00:00
-- url     : https://prove2.me/submissions/ae0be0fd-8d0d-42e3-90e5-e8b74a8a5e59

import Mathlib
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KapMulLast
import Theorems.hex_8e.hex_db.Thm_GlobalTheory_Tube_closed_G
import Theorems.hex_a8.hex_9c.Thm_GlobalTheory_Tube_cont_nsq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.Tube
variable {k : ℕ} {η : ℝ}
namespace GlobalTheory.Tube
theorem _root_.solution (hη : η = 1 ∨ η = -1) (t : ℝ) : MeasurableSet (tubeO k η t) :=
  (closed_G hη).measurableSet.inter (measurableSet_lt cont_nsq.measurable measurable_const)
end GlobalTheory.Tube
