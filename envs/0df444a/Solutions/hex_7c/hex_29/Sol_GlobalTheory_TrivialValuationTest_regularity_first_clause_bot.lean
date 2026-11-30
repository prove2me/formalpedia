-- Prove2me | solution 1 for GlobalTheory.TrivialValuationTest.regularity_first_clause_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:21:23.840029+00:00
-- url     : https://prove2.me/submissions/ec6e6aa0-5330-4b31-941f-31b326333943

import Mathlib
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_b3.hex_86.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_RegularityFirstClauseBot
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_4a.hex_49.Thm_Formalism_L2_Pj_isEval_evI
import Theorems.hex_87.hex_1d.Thm_Formalism_L2_Pj_nval_zero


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
theorem _root_.solution : RegularityR1Quotient Xo c (fun _ _ => ⊥) := by
  intro a n f hf _ q
  rw [(Submodule.mem_bot c.F).1 hf, ordQ, (isEval_evI q.y).zero (), nval_zero]
  exact le_top
end GlobalTheory.TrivialValuationTest
