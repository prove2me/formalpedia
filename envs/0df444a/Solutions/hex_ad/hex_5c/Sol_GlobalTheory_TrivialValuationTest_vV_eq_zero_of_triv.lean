-- Prove2me | solution 1 for GlobalTheory.TrivialValuationTest.vV_eq_zero_of_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:45:37.540904+00:00
-- url     : https://prove2.me/submissions/9b8af974-21d6-4634-9ee5-843affcceac3

import Mathlib
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_b3.hex_86.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_RegularityFirstClauseBot
import Theorems.hex_bb.hex_ab.Thm_GlobalTheory_TrivialValuationTest_vV_unit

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
theorem _root_.solution {T : CDVR} {ι : c.F →+* T.Fr} {y : IntFr Xo c T ι} (h : trivCls Xo c T ι y)
    {a : c.F} (ha : a ≠ 0) : vV T.V (ι a) = 0 := by
  obtain ⟨u, hu⟩ := h a ha
  rw [← hu]; exact vV_unit u
end GlobalTheory.TrivialValuationTest
