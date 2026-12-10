-- Prove2me | solution 1 for Formalism.L2.RowDataTransport.tw_heq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T08:22:43.429414+00:00
-- url     : https://prove2.me/submissions/fbf79f6c-bb9c-441c-b5f2-4760578f67ed

import Definitions.hex_78.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeSel
import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces
import Definitions.hex_48.hex_ef.Def_Formalism_LocalToGlobal_IndefiniteReal_TrISepWith
import Definitions.hex_c6.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteReal_RealTP
import Definitions.hex_9f.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_BrTied3Hold
import Definitions.hex_a0.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_ConstantGeTwentyEightAlt
import Definitions.hex_4a.hex_0c.Def_Formalism_LocalToGlobal_PtKOfReal
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_c1.hex_dd.Thm_Formalism_FourierDecayAlt_P_Qx5_Z1
import Theorems.hex_d9.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx5_Z2
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism Formalism.L2 Formalism.L2.RowDataTransport
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {Kc : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX}
namespace Formalism.L2.RowDataTransport
theorem _root_.solution {P : RowSideFamily ex} {Z1 Z2 : DefSub P.A3.fam3.amb3} (h : Z1 = Z2) {S1 : IndefData (P.A3.side3 P.P0 P.ψ0 Z1)}
    {S2 : IndefData (P.A3.side3 P.P0 P.ψ0 Z2)} (hS : HEq S1 S2) : S1.Tw = S2.Tw := by
  subst h
  rw [eq_of_heq hS]
end Formalism.L2.RowDataTransport
