-- Prove2me | solution 1 for Formalism.L2.DIV.numTie_iff_G
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T13:48:51.468239+00:00
-- url     : https://prove2.me/submissions/bbd59e04-8859-41ac-b04c-90343803c3b5

import Mathlib
import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces
import Definitions.hex_76.hex_e0.Def_Formalism_LocalToGlobal_Divisibility_MemberDIV
import Definitions.hex_91.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_RecTie
import Definitions.hex_7d.hex_c8.Def_Formalism_LocalToGlobal_Divisibility_TupUsed
import Theorems.hex_0b.hex_9f.Thm_Formalism_L2_DIV_numTieG_of
import Theorems.hex_9a.hex_cd.Thm_Formalism_L2_DIV_numTie_of_G

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.L2.Rows Formalism.L2.Indef
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {Kc : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX}
variable {P : RowSideFamily ex}
namespace Formalism.L2.DIV
theorem _root_.solution (hU : TupAllUsed P) : NumTie D P.A3.A (P.A3.indefDown P.S0) P.I.tup ↔ NumTieG P := ⟨numTieG_of, numTie_of_G hU⟩
end Formalism.L2.DIV
