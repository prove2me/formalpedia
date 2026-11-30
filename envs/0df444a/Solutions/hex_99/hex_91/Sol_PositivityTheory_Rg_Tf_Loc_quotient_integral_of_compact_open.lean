-- Prove2me | solution 1 for PositivityTheory.Rg.Tf.Loc.quotient_integral_of_compact_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:42:44.508774+00:00
-- url     : https://prove2.me/submissions/1dfc559c-b457-4cf0-8947-fa232c89806f

import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_16.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_QuotientIntegralOfCompactOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Tf PositivityTheory.Rg.Tf.Loc
namespace PositivityTheory.Rg.Tf.Loc
theorem _root_.solution (hT : T0) (h : QuotientIntegralCompactOpen) : H2 := by
  intro F _ _ _ _ n _ _ μG H μH h1 h2 h3 h4 Fn _ h5 h6 Rp h7 h8
  obtain ⟨-, -, ho, hc⟩ := hT.1 F n
  exact h F n μG H μH (unitGL F) ho hc h1 h2 h3 h4 Fn h5 h6 Rp h7 h8
end PositivityTheory.Rg.Tf.Loc
