-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.cT_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:05:52.717703+00:00
-- url     : https://prove2.me/submissions/2b249607-5aac-4920-92b2-d81a73e78df7

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_06.hex_af.Def_Lemmata_ProductIdentities_ProdInvZpowMulOfProdZpowEqOne
import Definitions.hex_e7.hex_75.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_THProvA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.BasicNotions.TH
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
variable (p q : ℕ)
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (M : Mat p q) : Formalism.UG.cT (starRingEnd ℂ) M = Mᴴ := rfl
end Formalism.MainNotions.DIV.Inh
