-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_D7_X__posDef_0de340c5ce0c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:56:45.922691+00:00
-- url     : https://prove2.me/submissions/e2773168-dd9a-4fe4-8acc-0ed716ac4d8a

import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Theorems.hex_b2.hex_2a.Thm_P2M_Formalism_BasicNotions_Spaces_X__posDef_bdf7ba32758c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField
open Formalism.BasicNotions.D7
variable (D : D7)
namespace Formalism.BasicNotions.D7
theorem _root_.solution : letI := D.host.cmStar; D.sp.X'.IsPosDef :=
  letI := D.host.cmStar; D.sp.X'_posDef (D.Y_sigval D.R.m le_rfl)
end Formalism.BasicNotions.D7
