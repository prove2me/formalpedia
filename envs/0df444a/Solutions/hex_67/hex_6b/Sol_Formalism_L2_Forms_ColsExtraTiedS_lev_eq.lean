-- Prove2me | solution 1 for Formalism.L2.Forms.ColsExtraTiedS.lev_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:17:41.97778+00:00
-- url     : https://prove2.me/submissions/913fb133-2c22-4a5c-a6c9-454f1ae8a76f

import Definitions.hex_74.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_BothSym
import Definitions.hex_b0.hex_ea.Def_Formalism_LocalToGlobal_HermitianColumns_FullSym
import Definitions.hex_a8.hex_44.Def_Formalism_LocalToGlobal_HermitianForms_ExtraSym

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.Forms
namespace Formalism.L2.Forms
namespace ColsExtraTiedS
theorem _root_.solution {D : D7} {C : ColsTiedSym D} {Fu : ColsFullS C} {L : SizeData₂ D} {hT : GatTies D}
    {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {K : Formalism.MainNotions.G.Consts} {Y : DivX D} {cX : ExtraC}
    {ex : Extra D L hT Gi Gl K Y cX} (h : ColsExtraTiedS Fu ex) : ex.lev = C.herm.base.lev0 :=
  h.join.lev_eq.trans (congrArg (fun H => H.base.lev0) Fu.2)
end ColsExtraTiedS
end Formalism.L2.Forms
