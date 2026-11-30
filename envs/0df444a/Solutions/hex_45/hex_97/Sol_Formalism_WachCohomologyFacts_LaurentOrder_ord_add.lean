-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.LaurentOrder.ord_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T18:22:34.035458+00:00
-- url     : https://prove2.me/submissions/1734ec18-c192-46e1-b698-1bb3ce8c692f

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
theorem _root_.solution {j : ℤ} {x y : LaurentSeries k} (hx : Ord j x) (hy : Ord j y) : Ord j (x + y) :=
  fun i hi => by rw [HahnSeries.coeff_add, hx i hi, hy i hi, add_zero]
end Formalism.WachCohomologyFacts.LaurentOrder
