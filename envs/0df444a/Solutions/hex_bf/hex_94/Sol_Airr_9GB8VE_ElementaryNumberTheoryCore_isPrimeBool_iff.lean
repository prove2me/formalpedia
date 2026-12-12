-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.isPrimeBool_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:56:37.450621+00:00
-- url     : https://prove2.me/submissions/3682e7be-f6e3-49ce-9b34-78d09d5dc729

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE
import Theorems.hex_55.hex_53.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_hasDivisorIn_true_iff

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (n : Nat) : isPrimeBool n = true ↔ IsPrime n := by
  unfold isPrimeBool IsPrime
  by_cases h2 : n < 2
  · simp [h2]; omega
  · simp only [h2, ↓reduceIte, Bool.not_eq_true']
    have hiff := hasDivisorIn_true_iff n 2 n (Nat.le_refl 2) (by omega)
    constructor
    · intro hfalse
      refine ⟨by omega, fun d hdvd => ?_⟩
      by_cases hd1 : d = 1
      · exact Or.inl hd1
      · by_cases hdn : d = n
        · exact Or.inr hdn
        · exfalso
          rcases hdvd with ⟨q, hq⟩
          have hd2 : 2 ≤ d := by
            by_cases h0 : d = 0
            · subst h0; simp at hq; omega
            · omega
          have hq2 : 2 ≤ q := by
            by_cases h0 : q = 0
            · subst h0; simp at hq; omega
            · by_cases hq1 : q = 1
              · subst hq1; simp at hq; omega
              · omega
          have hex : ∃ k, 2 ≤ k ∧ k * k ≤ n ∧ k ∣ n := by
            by_cases hdq : d ≤ q
            · exact ⟨d, hd2, by rw [hq]; exact Nat.mul_le_mul_left d hdq, ⟨q, hq⟩⟩
            · exact ⟨q, hq2, by rw [hq]; exact Nat.mul_le_mul_right q (by omega),
                     ⟨d, by rw [hq, Nat.mul_comm]⟩⟩
          have ht := hiff.mpr hex
          rw [hfalse] at ht
          contradiction
    · rintro ⟨_, hprime⟩
      cases hval : hasDivisorIn n 2 n with
      | false => rfl
      | true =>
        exfalso
        rcases hiff.mp hval with ⟨k, hk2, hk2n, hkdvd⟩
        rcases hprime k hkdvd with rfl | rfl
        · omega
        · have : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk2
          omega
