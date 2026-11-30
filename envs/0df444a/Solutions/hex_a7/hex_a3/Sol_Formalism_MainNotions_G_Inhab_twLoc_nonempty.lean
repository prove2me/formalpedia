-- Prove2me | solution 1 for Formalism.MainNotions.G.Inhab.twLoc_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:14:02.564201+00:00
-- url     : https://prove2.me/submissions/6d9dbc19-750e-4583-b5d3-f9652945fd6e

import Definitions.hex_6c.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLoc
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_13.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExistsHypothesesNonempty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.G.Inhab
theorem _root_.solution {D : D7} (Y : LatInst D) : Nonempty (Formalism.MainNotions.WeilJacquetShalikaLaw.TwLoc D Y) := ⟨twLocOf Y⟩
end Formalism.MainNotions.G.Inhab
