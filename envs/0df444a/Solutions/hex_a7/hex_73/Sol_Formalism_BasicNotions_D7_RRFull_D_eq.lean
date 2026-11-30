-- Prove2me | solution 1 for Formalism.BasicNotions.D7.RRFull.D_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:11:48.738715+00:00
-- url     : https://prove2.me/submissions/ad287198-4fa8-4cfa-ab1d-90a2122eaf19

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.D7
variable (D : D7)
variable {D}
namespace Formalism.BasicNotions.D7
namespace RRFull
theorem _root_.solution (h : D.RRFull) : (D.div.RR.rank : ℝ) = (1 - D.div.delP) * (D.div.Dall : ℝ) := by
  have := h.rank
  unfold DivData.Drows at this
  rw [this, D.delP_eq, D.Dall_eq]
  exact D.what₂.D_eq
end RRFull
end Formalism.BasicNotions.D7
