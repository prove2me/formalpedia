-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.l1_entry_sum_reindex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:39:54.815717+00:00
-- url     : https://prove2.me/submissions/cee132d7-3e5b-427f-aafb-6ae049a79cb0

import Definitions.hex_2b.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfB
import Definitions.hex_fb.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensL
import Definitions.hex_fd.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution (e : α ≃ β) (X : Matrix α α ℂ) :
    ∑ i, ∑ j, ‖reindex e e X i j‖ = ∑ i, ∑ j, ‖X i j‖ := by
  calc ∑ i, ∑ j, ‖reindex e e X i j‖ = ∑ i, ∑ j, ‖X (e.symm i) (e.symm j)‖ := rfl
    _ = ∑ i, ∑ j, ‖X i (e.symm j)‖ := e.symm.sum_comp (fun i => ∑ j, ‖X i (e.symm j)‖)
    _ = ∑ i, ∑ j, ‖X i j‖ := Finset.sum_congr rfl fun i _ => e.symm.sum_comp (fun j => ‖X i j‖)
end Formalism.MainNotions.S.Gauge
