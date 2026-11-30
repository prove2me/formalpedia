-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.LaurentOrder.T_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:20:15.146451+00:00
-- url     : https://prove2.me/submissions/a0b9f463-60ac-4c86-bf65-3c50c3e58feb

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Theorems.hex_74.hex_7d.Thm_Formalism_WachCohomologyFacts_LaurentOrder_coeff_vv_mul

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
theorem _root_.solution {j : ℤ} {x : LaurentSeries k} (hx : Ord j x) :
    (P.γ x - x).coeff (j + 1) = (j : k) * P.c₀ * x.coeff j := by
  have h := (P.γ_lead j x hx).2 (j + 1) (by omega)
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, coeff_vv_mul, smul_eq_mul, sub_eq_zero] at h
  exact h
end Formalism.WachCohomologyFacts.LaurentOrder
