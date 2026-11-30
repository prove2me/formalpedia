-- Prove2me | solution 1 for GlobalTheory.TrivialValuationTest.trivCls_powerSeries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:22:23.106792+00:00
-- url     : https://prove2.me/submissions/47b33349-7589-424b-9c74-edfaa0dbdd36

import Mathlib
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_b3.hex_86.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_RegularityFirstClauseBot
import Theorems.hex_b0.hex_88.Thm_GlobalTheory_TrivialValuationTest_powerSeries_const_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TrivialValuationTest
open Formalism.L2.Pj Formalism.L2.PjFree NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.TrivialValuationTest
theorem _root_.solution
    (y : IntFr Xo c (powerSeriesCDVR c.F)
      ((algebraMap (PowerSeries c.F) (FractionRing (PowerSeries c.F))).comp PowerSeries.C)) :
    trivCls Xo c _ _ y := fun a ha => powerSeries_const_unit c.F a ha
end GlobalTheory.TrivialValuationTest
