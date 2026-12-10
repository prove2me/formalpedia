-- Prove2me | solution 1 for Formalism.L2.DIV.DivRows3G.toRows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T13:48:45.485488+00:00
-- url     : https://prove2.me/submissions/2d499bdb-c6c8-4bb1-a7df-7f72f5075838

import Mathlib
import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces
import Definitions.hex_76.hex_e0.Def_Formalism_LocalToGlobal_Divisibility_MemberDIV
import Definitions.hex_91.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_RecTie
import Definitions.hex_7d.hex_c8.Def_Formalism_LocalToGlobal_Divisibility_TupUsed
import Theorems.hex_16.hex_02.Thm_Formalism_L2_DIV_lift_invariant_span_of_used
import Theorems.hex_71.hex_7b.Thm_Formalism_L2_DIV_thTheta_of_G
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
namespace DivRows3G
theorem _root_.solution (hU : TupAllUsed P) (h : DivRows3G P) :
    DivRows3 D P.A3 P.P0 P.ψ0 P.Ps P.ψs P.Zs P.S0 P.S1 ex.p0 P.C P.NuC P.I where
  sharpRR := h.sharpRR
  baseRR := h.baseRR
  divisionRows_rationalLift := lift_invariant_span_of_used hU h.divisionRows_rationalLift
  thTheta := thTheta_of_G hU h.thTheta
  num := numTie_of_G hU h.num
  colsBk := h.colsBk
end DivRows3G
end Formalism.L2.DIV
