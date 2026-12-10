-- Prove2me | solution 1 for Formalism.L2.DIV.numTie_of_G
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T11:48:37.0737+00:00
-- url     : https://prove2.me/submissions/4953bfb2-8171-4d56-b624-e8715c491724

import Mathlib
import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces
import Definitions.hex_76.hex_e0.Def_Formalism_LocalToGlobal_Divisibility_MemberDIV
import Definitions.hex_91.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_RecTie
import Definitions.hex_7d.hex_c8.Def_Formalism_LocalToGlobal_Divisibility_TupUsed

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
theorem _root_.solution (hU : TupAllUsed P) (h : NumTieG P) : NumTie D P.A3.A (P.A3.indefDown P.S0) P.I.tup := ⟨fun i t w => h.Ij i t (hU t) w, fun i t w => h.jw i t (hU t) w, h.etaJ⟩
end Formalism.L2.DIV
