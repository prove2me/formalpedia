-- Prove2me | solution 1 for P2M_Formalism_WachCohomologyFacts_LaurentOrder___level1_a3a939df1234
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:17:57.182515+00:00
-- url     : https://prove2.me/submissions/844f1042-c83b-4004-89e3-7920df4dd22c

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Theorems.hex_c3.hex_be.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_mono
import Theorems.hex_1f.hex_a3.Thm_Formalism_WachCohomologyFacts_LaurentOrder_coeff_mul_ord
import Theorems.hex_9c.hex_ec.Thm_Formalism_WachCohomologyFacts_LaurentOrder_V_ne_zero
import Theorems.hex_69.hex_0d.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___coeff0_0faf5a4b2550
import Theorems.hex_17.hex_5b.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder____ne_402086679711
import Theorems.hex_ec.hex_d1.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder_ord___7469cc7a2bf9
import Theorems.hex_d5.hex_4d.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___decomp_708968be46d1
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
theorem _root_.solution (hℓ : 1 ≤ ℓ) {b : ℤ} (hd : (ℓ : ℤ) ∣ b - 1) {x : LaurentSeries k} (hx : Ord b x)
    (hψ : P.ψ x = 0) : x.coeff b = 0 := by
  obtain ⟨m, c, hb, h1, h2⟩ := level_exists hℓ b
  have hc : c = 1 := (level_one_iff hℓ hb h1 h2).mpr hd
  have hw : Ord 1 (Φ P (-m) * x) := by
    have := ord_Φneg P m hx
    have e : b - ℓ * m = 1 := by rw [hb, hc]; ring
    rwa [e] at this
  have hψw : P.ψ (Φ P (-m) * x) = 0 := by
    have := ψ_decomp P m x
    rw [hψ] at this
    rcases mul_eq_zero.mp this.symm with h | h
    · exact absurd h (V_ne_zero m)
    · exact h
  have hc0 := ψ_coeff0 P hℓ (ord_mono hw (by norm_num))
  rw [hψw, hw 0 (by norm_num), zero_add, HahnSeries.coeff_zero] at hc0
  have hw1 : (Φ P (-m) * x).coeff 1 = 0 := by
    rcases mul_eq_zero.mp hc0.symm with h | h
    · exact h
    · exact absurd h (ψ₁_ne P hℓ)
  rw [Φ_decomp P m x, hb, hc, coeff_mul_ord (ord_Φ P m) hw, hw1, mul_zero]
end Formalism.WachCohomologyFacts.LaurentOrder
