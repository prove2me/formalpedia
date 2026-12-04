-- Prove2me | solution 1 for PositivityTheory.RgHe.SM.rr_comp_castSucc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:03:22.493671+00:00
-- url     : https://prove2.me/submissions/2704321a-3442-4bb2-90ed-e07f33815cf1

import Definitions.hex_7c.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_WordSpan
import Definitions.hex_79.hex_b4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmRowExp
import Definitions.hex_ee.hex_84.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmColExp
import Definitions.hex_ed.hex_1d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_RrCompCastSucc
import Theorems.hex_8d.hex_aa.Thm_PositivityTheory_RgHe_SM_rr_castSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.SM
open Formalism.REAL Formalism.FourierDecayAlt.P.CapelliAbstractCharacter
variable {N : ℕ}
namespace PositivityTheory.RgHe.SM
theorem _root_.solution (ι : Fin (N + 1) → Fin (N + 2)) (z : Fin (N + 2)) : rr ι z ∘ Fin.castSucc = ι := by
  funext i; exact rr_castSucc ι z i
end PositivityTheory.RgHe.SM
