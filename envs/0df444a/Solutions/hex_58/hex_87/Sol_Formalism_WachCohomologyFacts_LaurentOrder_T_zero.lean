-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.LaurentOrder.T_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:17:49.943645+00:00
-- url     : https://prove2.me/submissions/8199a7fc-c524-4e65-8135-f64f2e1e8d55

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Theorems.hex_45.hex_97.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_add
import Theorems.hex_c3.hex_be.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_mono
import Theorems.hex_ed.hex_49.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_mul
import Theorems.hex_1f.hex_a3.Thm_Formalism_WachCohomologyFacts_LaurentOrder_coeff_mul_ord
import Theorems.hex_dd.hex_98.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_V
import Theorems.hex_9c.hex_ec.Thm_Formalism_WachCohomologyFacts_LaurentOrder_V_ne_zero
import Theorems.hex_cc.hex_b6.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___single0_41b1328584e2
import Theorems.hex_69.hex_0d.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___coeff0_0faf5a4b2550
import Theorems.hex_17.hex_5b.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder____ne_402086679711
import Theorems.hex_ec.hex_d1.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder_ord___7469cc7a2bf9
import Theorems.hex_d5.hex_4d.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___decomp_708968be46d1
import Theorems.hex_16.hex_e5.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder_ord__neg_e198a3f9092c
import Theorems.hex_58.hex_7e.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___decomp_a98dfe59332d
import Theorems.hex_56.hex_11.Thm_Formalism_WachCohomologyFacts_LaurentOrder_T_ord
import Theorems.hex_9c.hex_84.Thm_Formalism_WachCohomologyFacts_LaurentOrder_T_coeff
import Theorems.hex_13.hex_ed.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___ord_fae439dfb76f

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
theorem _root_.solution (hℓ : 3 ≤ ℓ) {b : ℤ} (hd : (ℓ : ℤ) ∣ b) {x : LaurentSeries k} (hx : Ord b x)
    (hψ : P.ψ x = 0) :
    Ord (b + 2) (P.γ x - x) ∧ (P.γ x - x).coeff (b + 2) = -(P.c₀ / ψ₁ P) * x.coeff b := by
  obtain ⟨m, rfl⟩ := hd
  have hz : Ord 0 (Φ P (-m) * x) := by
    have := ord_Φneg P m hx; rwa [sub_self] at this
  have hψz : P.ψ (Φ P (-m) * x) = 0 := by
    have := ψ_decomp P m x
    rw [hψ] at this
    rcases mul_eq_zero.mp this.symm with h | h
    · exact absurd h (V_ne_zero m)
    · exact h
  have hxz : x = Φ P m * (Φ P (-m) * x) := Φ_decomp P m x
  generalize Φ P (-m) * x = z at hz hψz hxz
  have hz01 : z.coeff 0 + z.coeff 1 * ψ₁ P = 0 := by
    rw [← ψ_coeff0 P (by omega) hz, hψz, HahnSeries.coeff_zero]
  have hdd : Ord (m + 1) (P.γ (V k m) - V k m) := T_ord P (ord_V m)
  have hγΦ : P.γ (Φ P m) = Φ P m + P.φ (P.γ (V k m) - V k m) := by
    rw [Φ, P.γ_φ, map_sub]; ring
  have key : P.γ x - x = Φ P m * (P.γ z - z) + P.φ (P.γ (V k m) - V k m) * P.γ z := by
    rw [hxz, map_mul, hγΦ]; ring
  set y := z - HahnSeries.single 0 (z.coeff 0) with hydef
  have hyz : P.γ z - z = P.γ y - y := by
    rw [hydef, map_sub, γ_single0]; ring
  have hy : Ord 1 y := by
    intro i hi
    rw [hydef, HahnSeries.coeff_sub, HahnSeries.coeff_single]
    rcases (by omega : i < 0 ∨ i = 0) with h | h
    · rw [hz i h, if_neg (by omega), sub_zero]
    · subst h; simp
  have hy1 : y.coeff 1 = z.coeff 1 := by
    rw [hydef, HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by norm_num), sub_zero]
  have hT2 : Ord 2 (P.γ y - y) := by
    have := T_ord P hy; rwa [show (1 : ℤ) + 1 = 2 by norm_num] at this
  have hTc : (P.γ y - y).coeff 2 = P.c₀ * z.coeff 1 := by
    have := T_coeff P hy
    rw [show (1 : ℤ) + 1 = 2 by norm_num, Int.cast_one, one_mul, hy1] at this
    exact this
  have h1 := ord_mul (ord_Φ P m) hT2
  have h2 := ord_mul (P.φ_ord (m + 1) _ hdd) (γ_ord P hz)
  have e2 : (ℓ : ℤ) * (m + 1) + 0 = ℓ * m + ℓ := by ring
  rw [e2] at h2
  rw [key, ← hyz] at *
  refine ⟨ord_add h1 (ord_mono h2 (by omega)), ?_⟩
  rw [HahnSeries.coeff_add, coeff_mul_ord (ord_Φ P m) hT2, h2 _ (by omega), add_zero, hyz, hTc]
  conv_rhs => rw [hxz]
  have e0 := coeff_mul_ord (ord_Φ P m) hz
  rw [add_zero] at e0
  rw [e0]
  have hz0 : z.coeff 0 = -(z.coeff 1 * ψ₁ P) := eq_neg_of_add_eq_zero_left hz01
  rw [hz0]
  have := ψ₁_ne P (by omega)
  field_simp
end Formalism.WachCohomologyFacts.LaurentOrder
