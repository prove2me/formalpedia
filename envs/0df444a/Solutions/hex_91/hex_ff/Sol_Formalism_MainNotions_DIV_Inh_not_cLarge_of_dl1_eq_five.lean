-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.not_cLarge_of_dl1_eq_five
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:08:20.984073+00:00
-- url     : https://prove2.me/submissions/809de061-68d4-4b2e-aecb-0efed38bbee2

import Definitions.hex_27.hex_e9.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitPlaces
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_4a.hex_18.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitAdmissibleOfSplitBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (C : ℝ) (K : Formalism.MainNotions.G.Consts) (ce : ErrC) (hC : 11 ≤ C) (hK : K.dl1 = 5) : ¬ CLarge C C K ce := by
  intro h
  have h1 := h.dl1
  linarith
end Formalism.MainNotions.DIV.Inh
