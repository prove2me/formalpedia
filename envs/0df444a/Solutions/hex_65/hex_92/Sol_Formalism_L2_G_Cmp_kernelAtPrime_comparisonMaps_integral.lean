-- Prove2me | solution 1 for Formalism.L2.G.Cmp.kernelAtPrime_comparisonMaps_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:25:18.537129+00:00
-- url     : https://prove2.me/submissions/87bb37e0-0238-4432-9b4d-d0e36b721d58

import Definitions.hex_15.hex_9c.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ChainFirstChainK
import Definitions.hex_4a.hex_bf.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ComparisonZeroEmbedding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
namespace Formalism.L2.G.Cmp
theorem _root_.solution {D : D7} (Gt : GatTies D) {c : LatCmp D} {Tw : TwForms D} {u : D.what₂.Word} {w : D.what₂.places.Pl}
    [Fact (D.what₂.places.resChar w).Prime]
    {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
    (K : KerData D c Tw u w h Lv) : (kerAtP_of Gt K).CmpIntAll := by
  rintro (_ | j) hj
  · exact cmpZero_int c Tw u w h
  · exact K.intS j hj
end Formalism.L2.G.Cmp
