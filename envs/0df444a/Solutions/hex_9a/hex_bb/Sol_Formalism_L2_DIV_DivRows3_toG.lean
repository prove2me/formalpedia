-- Prove2me | solution 1 for Formalism.L2.DIV.DivRows3.toG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T13:48:37.272478+00:00
-- url     : https://prove2.me/submissions/619f2dc1-e2e4-4ccd-8756-b59f0cfb5726

import Mathlib
import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces
import Definitions.hex_76.hex_e0.Def_Formalism_LocalToGlobal_Divisibility_MemberDIV
import Definitions.hex_91.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_RecTie
import Definitions.hex_7d.hex_c8.Def_Formalism_LocalToGlobal_Divisibility_TupUsed
import Theorems.hex_ac.hex_52.Thm_Formalism_L2_DIV_lift_invariant_span_used_of
import Theorems.hex_27.hex_6e.Thm_Formalism_L2_DIV_thThetaG_of
import Theorems.hex_0b.hex_9f.Thm_Formalism_L2_DIV_numTieG_of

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
namespace DivRows3
theorem _root_.solution (h : DivRows3 D P.A3 P.P0 P.ψ0 P.Ps P.ψs P.Zs P.S0 P.S1 ex.p0 P.C P.NuC P.I) : DivRows3G P where
  sharpRR := h.sharpRR
  baseRR := h.baseRR
  divisionRows_rationalLift := lift_invariant_span_used_of h.divisionRows_rationalLift
  thTheta := thThetaG_of h.thTheta
  num := numTieG_of h.num
  colsBk := h.colsBk
end DivRows3
end Formalism.L2.DIV
