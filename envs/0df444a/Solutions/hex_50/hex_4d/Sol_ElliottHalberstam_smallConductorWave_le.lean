-- Prove2me | solution 1 for ElliottHalberstam.smallConductorWave_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:23:34.389959+00:00
-- url     : https://prove2.me/submissions/d5821f89-38cb-4618-978f-fa9022fbf9a6

import Mathlib
import Definitions.hex_40.hex_a3.Def_EH_LargeConductor
import Theorems.hex_c8.hex_1e.Thm_ElliottHalberstam_sum_ne_one_le_sum_divisors

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution (x : ℝ) (D : ℕ) {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) :
    ‖smallConductorWave x D a‖ / (q.totient : ℝ) ≤ smallConductorMass x D q := by
  let G : CharPair → ℝ := fun s ↦ if s.1 ≤ D then ‖psiChar x s.2‖ else 0
  have hG (s) : 0 ≤ G s := by unfold G; split <;> positivity
  rw [smallConductorMass, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), G (primitivePair χ) := by
      unfold smallConductorWave
      refine (norm_sum_le _ _).trans ?_
      rw [sum_filter]
      refine sum_le_sum fun χ _ ↦ ?_
      simp only [G, primitivePair, norm_mul, RCLike.norm_conj, χ.unit_norm_eq_one a, one_mul]
      exact le_rfl
    _ ≤ _ := by
      refine (sum_ne_one_le_sum_divisors G hG).trans ?_
      refine sum_le_sum fun d _ ↦ ?_
      by_cases hd : d ≤ D
      · simp only [G, hd, if_true]
        exact le_rfl
      · simp [G, hd]
