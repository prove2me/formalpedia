-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.LaurentOrder.coeff_vv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:53:35.197739+00:00
-- url     : https://prove2.me/submissions/10f814b4-8354-4caf-88a4-c78f70503851

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WachCohomologyFacts.TopB
open Formalism Formalism.WachCohomologyFacts Formalism.WachCohomologyFacts.LaurentOrder
variable {k : Type} [Field k]
namespace Formalism.WachCohomologyFacts.LaurentOrder
theorem _root_.solution (j : ℤ) (x : LaurentSeries k) : (vv k * x).coeff (j + 1) = x.coeff j := by
  rw [vv, HahnSeries.coeff_single_mul_add, one_mul]
end Formalism.WachCohomologyFacts.LaurentOrder
