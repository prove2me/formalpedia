-- Prove2me | solution 1 for Formalism.L2.N.ExtNRows3.wf0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:17:34.522656+00:00
-- url     : https://prove2.me/submissions/deb30631-5d16-4ef6-b85f-9fb3787dd1b6

import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces
import Definitions.hex_e5.hex_42.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefUse
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue
import Definitions.hex_17.hex_25.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ExtNRowsGen
import Definitions.hex_ad.hex_2d.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_BaseRowsEqRecordRows
import Theorems.hex_c6.hex_0a.Thm_Formalism_L2_DIV_DefFam3_side_well_formed
import Theorems.hex_1f.hex_10.Thm_Formalism_L2_DIV_FamIn3_side_well_formed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Module
open Formalism Formalism.L2 Formalism.L2.N Formalism.L2.N.ExtNRows3
open Formalism.L2.N.ExtNRows
open Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {K : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl K Y cX}
variable (T : TiedDataSK ex) (P : RowSideFamily ex) (hp : RowSideDetermined T P) (hL : RowsHoldLam3 P) (h : RowsHold0_3 P)
include h
namespace Formalism.L2.N.ExtNRows3
theorem _root_.solution : (P.A3.side3 P.P0 P.ψ0 P.Zs).WF := by
  obtain ⟨s, hs⟩ := h.famOk
  exact P.A3.side_well_formed hs _ _ _ h.zsSt h.zsBl h.famSep
end Formalism.L2.N.ExtNRows3
