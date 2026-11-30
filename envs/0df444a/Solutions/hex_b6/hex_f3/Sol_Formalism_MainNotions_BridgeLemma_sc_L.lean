-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.sc_L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:03:21.589964+00:00
-- url     : https://prove2.me/submissions/1a325094-ae30-4dd2-a1c7-1f27b37db545

import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_60.hex_07.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CntPartners
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {x : ℝ} (hx : Fm.x1 < x) (i : Fm.Ix x) : (Fm.L x i).sc.L = x ^ eps := by
  rw [Formalism.BasicNotions.Scale.L, Fm.L_x x i hx, Fm.L_eps]
end Formalism.MainNotions.BridgeLemma
