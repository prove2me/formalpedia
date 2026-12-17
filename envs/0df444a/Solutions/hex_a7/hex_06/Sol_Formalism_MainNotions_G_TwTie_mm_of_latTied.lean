-- Prove2me | solution 1 for Formalism.MainNotions.G.TwTie.mm_of_latTied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:01:51.626908+00:00
-- url     : https://prove2.me/submissions/400384cf-cc3c-46f6-8d5b-09af55c60dc5

import Definitions.hex_e1.hex_0d.Def_Formalism_SharpRestriction_SmoothDesignExistence_SumOverPrimesHypotheses
import Definitions.hex_15.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_LatticeMultiplicityLemmas_LatticeMultiplicityCheck_Retype
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TwTie
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
namespace Formalism.MainNotions.G.TwTie
theorem _root_.solution {D : D7} {L : SizeData₂ D} (hT : GatTies D) (X : G.Inst D L) (Y : G.LatInst D) (h : G.LatTied hT X Y)
    (u : D.what₂.Word) (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) :
    (Y.Fl u w hg).mm = D.R.m := (h u w hg).1
end Formalism.MainNotions.G.TwTie
