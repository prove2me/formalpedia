-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.exists_prime_dvd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:58:00.949926+00:00
-- url     : https://prove2.me/submissions/c548f26e-8305-45e1-89bd-ffcfc30fa319

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE
import Theorems.hex_55.hex_53.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_hasDivisorIn_true_iff
import Theorems.hex_bf.hex_94.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_isPrimeBool_iff
import Theorems.hex_4e.hex_f3.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_strongInd

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution {n : Nat} (hn : 2 ≤ n) : ∃ p, IsPrime p ∧ p ∣ n := by
  induction n using strongInd with
  | _ n ih =>
    by_cases hp : isPrimeBool n = true
    · exact ⟨n, (isPrimeBool_iff n).mp hp, Nat.dvd_refl n⟩
    · have hnot : hasDivisorIn n 2 n = true := by
        unfold isPrimeBool at hp
        have h2 : ¬(n < 2) := by omega
        simp only [h2, ↓reduceIte] at hp
        cases hval : hasDivisorIn n 2 n with
        | true => rfl
        | false => rw [hval] at hp; contradiction
      rcases (hasDivisorIn_true_iff n 2 n (Nat.le_refl 2) (by omega)).mp hnot with
        ⟨d, hd2, hd2n, hddvd⟩
      have hd_lt : d < n := by
        have : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd2
        omega
      rcases ih d hd_lt hd2 with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hddvd⟩
