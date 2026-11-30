-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.LaurentOrder.Gam_lead
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:44:56.589175+00:00
-- url     : https://prove2.me/submissions/50fd4b0a-59f9-4ba9-bc19-1d3663e5c0e0

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Theorems.hex_45.hex_97.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_add
import Theorems.hex_c3.hex_be.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_mono
import Theorems.hex_ac.hex_5a.Thm_Formalism_WachCohomologyFacts_LaurentOrder_cb_le
import Theorems.hex_36.hex_0b.Thm_Formalism_WachCohomologyFacts_LaurentOrder_T_lead
import Theorems.hex_77.hex_ec.Thm_Formalism_WachCohomologyFacts_LaurentOrder_Gam_sub_eq
import Theorems.hex_c8.hex_cd.Thm_Formalism_WachCohomologyFacts_LaurentOrder_Eg_ord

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
variable {ℓ : ℕ} (P : PsiData k ℓ) {n : ℕ} (g : Fin n → Fin n → LaurentSeries k)
variable (hg : ∀ i j, Ord 1 (g i j - if i = j then 1 else 0))
include hg
namespace Formalism.WachCohomologyFacts.LaurentOrder
theorem _root_.solution (hℓ : 3 ≤ ℓ) {b : ℤ} {x : Fin n → LaurentSeries k} (hx : XS P b x) (m : Fin n) :
    Ord (cb ℓ b) ((Gam P g x - x) m) ∧
      ((Gam P g x - x) m).coeff (cb ℓ b) = κ P b * (x m).coeff b := by
  rw [Gam_sub_eq]
  obtain ⟨h1, h2⟩ := T_lead P hℓ (hx m).1 (hx m).2
  have hE := Eg_ord P g hg (fun j => (hx j).1) m
  have hle := cb_le ℓ b
  refine ⟨ord_add h1 (ord_mono hE (by omega)), ?_⟩
  rw [HahnSeries.coeff_add, h2, hE _ (by omega), add_zero]
end Formalism.WachCohomologyFacts.LaurentOrder
