-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.half_finrank_mem_pairingValues
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:07:59.916429+00:00
-- url     : https://prove2.me/submissions/727d3c5e-327f-4007-8f7a-59ffab0adfe3

import Mathlib
import Definitions.hex_38.hex_df.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_TraceFormDualSystem
import Theorems.hex_a1.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceFormDualSystem_pairing_ofFamily
import Theorems.hex_12.hex_4f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceFormDualSystem_traceForm_one_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem
variable (E : Type) [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem
theorem _root_.solution :
    ((Module.finrank ℚ E : ℝ) / 2) ∈ pairingValues (traceForm E) := by
  refine ⟨Exponent.ofFamily (fun _ : Unit => (1 : 𝓞 E)) fun y hy => ?_, ?_⟩
  · exact LinearMap.ext_ring (by simpa using hy ())
  · show pairing _ _ = _
    rw [pairing_ofFamily]
    simp [quad, traceForm_one_one]
end GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem
