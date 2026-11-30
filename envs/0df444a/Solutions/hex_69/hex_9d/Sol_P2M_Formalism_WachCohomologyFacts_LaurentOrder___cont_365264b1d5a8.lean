-- Prove2me | solution 1 for P2M_Formalism_WachCohomologyFacts_LaurentOrder___cont_365264b1d5a8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:51:08.864918+00:00
-- url     : https://prove2.me/submissions/bdf41923-6e2a-45b4-b7b7-769baf11285b

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Theorems.hex_ed.hex_49.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_mul
import Theorems.hex_dd.hex_98.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_V
import Theorems.hex_15.hex_0c.Thm_Formalism_WachCohomologyFacts_LaurentOrder_psi_order_zero_of_order
import Theorems.hex_16.hex_e5.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder_ord__neg_e198a3f9092c
import Theorems.hex_58.hex_7e.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___decomp_a98dfe59332d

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
variable {ℓ : ℕ} (P : PsiData k ℓ)
namespace Formalism.WachCohomologyFacts.LaurentOrder
theorem _root_.solution (hℓ : 2 ≤ ℓ) (N : ℤ) {x : LaurentSeries k} (hx : Ord (ℓ * N) x) : Ord N (P.ψ x) := by
  rw [ψ_decomp P N x]
  have hw := ord_Φneg P N hx
  rw [sub_self] at hw
  have := ord_mul (ord_V (k := k) N) (psi_order_zero_of_order P (c := 0) (by omega) (by norm_num) hw)
  rwa [add_zero] at this
end Formalism.WachCohomologyFacts.LaurentOrder
