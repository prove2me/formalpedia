-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.LaurentOrder.surj_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:57:56.68843+00:00
-- url     : https://prove2.me/submissions/fc6cf753-a4d9-483b-b5e2-a06b388005c8

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Theorems.hex_c8.hex_22.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_zero
import Theorems.hex_f1.hex_c8.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_sub
import Theorems.hex_c3.hex_be.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_mono
import Theorems.hex_f9.hex_a9.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_succ
import Theorems.hex_46.hex_4e.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___lift_6bd90f6cebc9
import Theorems.hex_d6.hex_79.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___ne_8e3ef08d76c7
import Theorems.hex_7f.hex_db.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder_Gam___efffa85c2647
import Theorems.hex_6d.hex_b6.Thm_Formalism_WachCohomologyFacts_LaurentOrder_Gam_zero
import Theorems.hex_db.hex_71.Thm_Formalism_WachCohomologyFacts_LaurentOrder_XS_zero
import Theorems.hex_9c.hex_3a.Thm_Formalism_WachCohomologyFacts_LaurentOrder_XS_mono
import Theorems.hex_5a.hex_db.Thm_Formalism_WachCohomologyFacts_LaurentOrder_Gam_lead
import Theorems.hex_59.hex_e1.Thm_Formalism_WachCohomologyFacts_LaurentOrder_level1_X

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
theorem _root_.solution [CharP k ℓ] (hℓ : 5 ≤ ℓ) {a : ℤ} (ha : ¬ (ℓ : ℤ) ∣ a - 1) {c : ℤ} (hc : a + 1 ≤ c)
    {r : Fin n → LaurentSeries k} (hr : XS P c r) :
    ∃ D : Fin n → LaurentSeries k, XS P a D ∧ (∀ j, Ord (c - 2) (D j)) ∧
      XS P (c + 1) (r - (Gam P g D - D)) := by
  by_cases hc1 : (ℓ : ℤ) ∣ c - 1
  · refine ⟨0, XS_zero P a, fun j => ord_zero _, ?_⟩
    rw [Gam_zero, sub_zero, sub_zero]
    exact level1_X P (by omega) hc1 hr

  obtain ⟨b, hbc, hb1, hba, hb2⟩ : ∃ b : ℤ, cb ℓ b = c ∧ ¬ (ℓ : ℤ) ∣ b - 1 ∧ a ≤ b ∧ c - 2 ≤ b := by
    by_cases hc2 : (ℓ : ℤ) ∣ c - 2
    · refine ⟨c - 2, ?_, ?_, ?_, le_rfl⟩
      · unfold cb; rw [if_pos hc2]; ring
      · intro h
        have : (ℓ : ℤ) ∣ 1 := by
          have := dvd_sub hc2 h
          rwa [show c - 2 - (c - 2 - 1) = 1 by ring] at this
        have := Int.le_of_dvd one_pos this
        omega
      · by_contra hlt
        have : c = a + 1 := by omega
        subst this
        exact ha (by rwa [show a + 1 - 2 = a - 1 by ring] at hc2)
    · refine ⟨c - 1, ?_, ?_, by omega, by omega⟩
      · unfold cb; rw [if_neg (by rwa [show c - 1 = c - 1 by rfl])]; ring
      · rwa [show c - 1 - 1 = c - 2 by ring]
  have hκ := κ_ne P (by omega) b
  have hlift : ∀ j, ∃ x : LaurentSeries k, Ord b x ∧ P.ψ x = 0 ∧ x.coeff b = (r j).coeff c / κ P b :=
    fun j => ψ_lift P (by omega) hb1 _
  choose D hD1 hD2 hD3 using hlift
  have hDX : XS P b D := fun j => ⟨hD1 j, hD2 j⟩
  refine ⟨D, XS_mono P hDX hba, fun j => ord_mono (hD1 j) hb2, ?_⟩
  intro j
  obtain ⟨l1, l2⟩ := Gam_lead P g hg (by omega) hDX j
  rw [hbc] at l1 l2
  refine ⟨ord_succ (ord_sub (hr j).1 l1) ?_, ?_⟩
  · rw [Pi.sub_apply, HahnSeries.coeff_sub, l2, hD3 j, mul_div_cancel₀ _ hκ, sub_self]
  · rw [Pi.sub_apply, map_sub, (hr j).2, Gam_ψ P g (fun j => (hD2 j)) j, sub_zero]
end Formalism.WachCohomologyFacts.LaurentOrder
