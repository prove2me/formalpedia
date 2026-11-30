-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.hodge_tate_cokernel_sharp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:51:31.652141+00:00
-- url     : https://prove2.me/submissions/04b3b138-bb61-4ba7-84b5-b8a225070209

import Mathlib
import Definitions.hex_dd.hex_dd.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeTateCokerSharp
import Definitions.hex_53.hex_08.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Farsharp
import Definitions.hex_70.hex_40.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateCokernelSharp
import Theorems.hex_22.hex_31.Thm_PositivityTheory_HtPt_Farsharp_hodgeTateCokerSharp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT
namespace GlobalTheory.CompanionTheory.Ar.HT
theorem _root_.solution : GlobalTheory.CompanionTheory.Ar.HT.HodgeTateCokerSharp :=
  PositivityTheory.HtPt.Farsharp.hodgeTateCokerSharp
end GlobalTheory.CompanionTheory.Ar.HT
