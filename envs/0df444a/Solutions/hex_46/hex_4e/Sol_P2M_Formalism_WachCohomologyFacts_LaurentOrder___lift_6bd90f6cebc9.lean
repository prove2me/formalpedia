-- Prove2me | solution 1 for P2M_Formalism_WachCohomologyFacts_LaurentOrder___lift_6bd90f6cebc9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:58:46.358933+00:00
-- url     : https://prove2.me/submissions/1db0ce45-b997-4da6-9d55-1b76f81a8e32

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Theorems.hex_f1.hex_c8.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_sub
import Theorems.hex_6b.hex_95.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_smul
import Theorems.hex_c3.hex_be.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_mono
import Theorems.hex_ed.hex_49.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_mul
import Theorems.hex_dd.hex_98.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_V
import Theorems.hex_3b.hex_b0.Thm_Formalism_WachCohomologyFacts_LaurentOrder_coeff_V
import Theorems.hex_15.hex_0c.Thm_Formalism_WachCohomologyFacts_LaurentOrder_psi_order_zero_of_order
import Theorems.hex_c0.hex_1f.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___surj_5a40e5a1ff46
import Theorems.hex_ec.hex_d1.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder_ord___7469cc7a2bf9
import Theorems.hex_c3.hex_f6.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder_____a726d6c9ec83
import Theorems.hex_16.hex_e5.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder_ord__neg_e198a3f9092c
import Theorems.hex_58.hex_7e.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___decomp_a98dfe59332d
import Theorems.hex_d0.hex_de.Thm_Formalism_WachCohomologyFacts_LaurentOrder_level_exists
import Theorems.hex_e4.hex_ef.Thm_Formalism_WachCohomologyFacts_LaurentOrder_level_one_iff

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
theorem _root_.solution (hℓ : 1 ≤ ℓ) {b : ℤ} (hd : ¬ (ℓ : ℤ) ∣ b - 1) (α : k) :
    ∃ x : LaurentSeries k, Ord b x ∧ P.ψ x = 0 ∧ x.coeff b = α := by
  obtain ⟨m, c, hb, h1, h2⟩ := level_exists hℓ b
  have hc : c ≤ 0 := by
    rcases lt_or_eq_of_le h2 with h | h
    · omega
    · exact absurd ((level_one_iff hℓ hb h1 h2).mp h) hd
  set y : LaurentSeries k := α • V k b
  have hy : Ord b y := ord_smul α (ord_V b)
  have hw : Ord c (Φ P (-m) * y) := by
    have := ord_Φneg P m hy
    have e : b - ℓ * m = c := by rw [hb]; ring
    rwa [e] at this
  obtain ⟨z, hz, hze⟩ := ψ_surj P (c := c + 1) (by omega) (by omega) (psi_order_zero_of_order P h1 h2 hw)
  refine ⟨y - Φ P m * z, ?_, ?_, ?_⟩
  · have := ord_mul (ord_Φ P m) hz
    have e : (ℓ : ℤ) * m + (c + 1) = b + 1 := by rw [hb]; ring
    rw [e] at this
    exact ord_sub hy (ord_mono this (by omega))
  · rw [map_sub, ψ_Φ, hze, ← ψ_decomp, sub_self]
  · have := ord_mul (ord_Φ P m) hz
    have e : (ℓ : ℤ) * m + (c + 1) = b + 1 := by rw [hb]; ring
    rw [e] at this
    rw [HahnSeries.coeff_sub, this b (by omega), sub_zero, HahnSeries.coeff_smul, coeff_V, smul_eq_mul,
      mul_one]
end Formalism.WachCohomologyFacts.LaurentOrder
