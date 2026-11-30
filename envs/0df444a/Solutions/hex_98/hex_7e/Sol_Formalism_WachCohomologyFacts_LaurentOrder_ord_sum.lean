-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.LaurentOrder.ord_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:57:01.337861+00:00
-- url     : https://prove2.me/submissions/82fa6b4b-e767-4f56-9c03-d3b4593cd727

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Theorems.hex_c8.hex_22.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_zero
import Theorems.hex_45.hex_97.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_add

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
theorem _root_.solution {ι : Type} (s : Finset ι) {j : ℤ} (f : ι → LaurentSeries k)
    (h : ∀ i ∈ s, Ord j (f i)) : Ord j (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ord_zero j
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ord_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end Formalism.WachCohomologyFacts.LaurentOrder
