-- Prove2me | solution 1 for AirrF39SrgSedentariness.trinomial_case_A_neg2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:31:42.651843+00:00
-- url     : https://prove2.me/submissions/3610e6ab-ba05-4d6b-8c6b-5efbcf9dd714

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G
import Theorems.hex_76.hex_3d.Thm_AirrF39SrgSedentariness_sq_add
import Theorems.hex_ce.hex_08.Thm_AirrF39SrgSedentariness_sq_eq_one_imp_eq_one

open AirrF39SrgSedentariness

theorem solution (f g : Nat) :
    f * f + g * g = 2 * f * g + 1 ↔ f = g + 1 ∨ g = f + 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases hfg : f ≥ g
    · have h1 : (f - g) * (f - g) = 1 := by
        have hfg_eq : f = (f - g) + g := by omega
        have hsq : f * f = (f - g) * (f - g) + 2 * (f - g) * g + g * g := by
          conv => lhs; rw [hfg_eq]
          exact sq_add (f - g) g
        have h2fg : 2 * f * g = 2 * (f - g) * g + 2 * g * g := by
          conv => lhs; rw [hfg_eq]
          simp only [Nat.mul_add, Nat.add_mul]
        have h2gg : 2 * g * g = g * g + g * g := by rw [Nat.two_mul, Nat.add_mul]
        omega
      have hdiff : f - g = 1 := sq_eq_one_imp_eq_one (f - g) h1
      exact Or.inl (by omega)
    · have h1 : (g - f) * (g - f) = 1 := by
        have hgf_eq : g = (g - f) + f := by omega
        have hsq : g * g = (g - f) * (g - f) + 2 * (g - f) * f + f * f := by
          conv => lhs; rw [hgf_eq]
          exact sq_add (g - f) f
        have h2fg : 2 * f * g = 2 * (g - f) * f + 2 * f * f := by
          have hcomm : 2 * f * g = 2 * g * f := by
            rw [Nat.mul_assoc, Nat.mul_comm f g, ← Nat.mul_assoc]
          rw [hcomm]
          conv => lhs; rw [hgf_eq]
          simp only [Nat.mul_add, Nat.add_mul]
        have h2ff : 2 * f * f = f * f + f * f := by rw [Nat.two_mul, Nat.add_mul]
        omega
      have hdiff : g - f = 1 := sq_eq_one_imp_eq_one (g - f) h1
      exact Or.inr (by omega)
  · cases h with
    | inl h1 =>
      rw [h1]
      have hs := sq_add g 1
      simp only [Nat.mul_one, Nat.one_mul, Nat.mul_add, Nat.add_mul] at hs ⊢
      have h2g : 2 * g * g = g * g + g * g := by rw [Nat.two_mul, Nat.add_mul]
      omega
    | inr h2 =>
      rw [h2]
      have hs := sq_add f 1
      simp only [Nat.mul_one, Nat.one_mul, Nat.mul_add, Nat.add_mul] at hs ⊢
      have h2f : 2 * f * f = f * f + f * f := by rw [Nat.two_mul, Nat.add_mul]
      omega
