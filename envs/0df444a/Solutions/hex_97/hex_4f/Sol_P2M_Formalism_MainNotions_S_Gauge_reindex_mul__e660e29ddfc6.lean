-- Prove2me | solution 1 for P2M_Formalism_MainNotions_S_Gauge_reindex_mul__e660e29ddfc6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:12:42.191211+00:00
-- url     : https://prove2.me/submissions/03f9a385-b67a-4bcf-8aec-794d6e5f29cc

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
theorem _root_.solution (e : α ≃ β) (A B : Matrix α α ℂ) : reindex e e (A * B) = reindex e e A * reindex e e B := by
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
end Formalism.MainNotions.S.Gauge
