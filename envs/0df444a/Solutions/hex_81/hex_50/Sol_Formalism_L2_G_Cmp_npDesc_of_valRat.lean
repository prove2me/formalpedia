-- Prove2me | solution 1 for Formalism.L2.G.Cmp.npDesc_of_valRat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:07:20.88715+00:00
-- url     : https://prove2.me/submissions/387e1f5e-bced-4842-bed2-a3c87e606055

import Definitions.hex_0f.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_YvRatOfValRat
import Definitions.hex_08.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_JointsLit
import Definitions.hex_ad.hex_b9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NpDescOfValRat
import Theorems.hex_52.hex_60.Thm_Formalism_L2_G_Cmp_yvRat
import Theorems.hex_7d.hex_0a.Thm_Formalism_MainNotions_G_Joints_Lit_NPDesc_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.BasicNotions
variable {D : D7} (c : LatCmp D)
namespace Formalism.L2.G.Cmp
theorem _root_.solution {L : SizeData₂ D} (hT : GatTies D) (X : Inst D L) (Y : LatInst D) (K : Consts)
    (hv : c.VramDef Y) (h : ValRat c) : c.NPDesc X Y K :=
  Formalism.MainNotions.G.Joints.Lit.NPDesc_of c hT X Y K hv (yvRat c h)
end Formalism.L2.G.Cmp
