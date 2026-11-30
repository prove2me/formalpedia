-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.LaurentOrder.Gam_sub_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:36:50.873972+00:00
-- url     : https://prove2.me/submissions/bff987cf-b9e5-4b94-ac8d-b68512f34b1e

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Theorems.hex_98.hex_d0.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___sub___72e1e824243c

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
variable {n : ℕ} (g : Fin n → Fin n → LaurentSeries k)
namespace Formalism.WachCohomologyFacts.LaurentOrder
theorem _root_.solution (x : Fin n → LaurentSeries k) (m : Fin n) :
    (Gam P g x - x) m = (P.γ (x m) - x m) + Eg P g x m := by
  simp only [Gam, Eg, Pi.sub_apply, φ_sub_δ, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring
end Formalism.WachCohomologyFacts.LaurentOrder
