-- Prove2me | solution 1 for EdgeReconV2.legendreSum_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:28:03.160048+00:00
-- url     : https://prove2.me/submissions/6079d797-8a19-4981-8083-9a223b68aaca

import Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85
import Theorems.hex_6b.hex_71.Thm_EdgeReconV2_padicVal_dvd_self

open EdgeReconV2 EdgeReconV2.Perm

theorem solution {p : Nat} (hp : IsPrime p) :
    ∀ (s n : Nat), n + 1 < p ^ s →
      legendreSum p s (n + 1) = legendreSum p s n + padicVal p hp.1 (n + 1) := by
  -- Prove for EVERY j ≥ 1: `(n + 1) / p^j = n / p^j + (if p^j ∣ (n + 1) then 1 else 0)`!
  have hdiv_step : ∀ (d n : Nat), 0 < d →
      (n + 1) / d = n / d + (if d ∣ (n + 1) then 1 else 0) := by
    intro d n hd
    by_cases hdvd : d ∣ (n + 1)
    · simp only [hdvd, ↓reduceIte]
      rcases hdvd with ⟨q, hq⟩
      have hq_pos : 0 < q := by
        cases q with
        | zero => simp at hq
        | succ _ => exact Nat.succ_pos _
      have h1 : (n + 1) / d = q := by rw [hq, Nat.mul_div_cancel_left q hd]
      have h2 : n / d = q - 1 := by
        have hn : n = d * (q - 1) + (d - 1) := by
          have : d * q = d * (q - 1) + d := by
            have hq1 : q = (q - 1) + 1 := by omega
            conv => lhs; rw [hq1]
            rw [Nat.mul_add, Nat.mul_one]
          omega
        rw [hn, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega : d - 1 < d), Nat.add_zero]
      omega
    · simp only [hdvd, ↓reduceIte, Nat.add_zero]
      have hmod : (n + 1) % d ≠ 0 := fun hm => hdvd (Nat.dvd_of_mod_eq_zero hm)
      have hdm := Nat.div_add_mod (n + 1) d
      have hlt := Nat.mod_lt (n + 1) hd
      have hn : n = d * ((n + 1) / d) + ((n + 1) % d - 1) := by omega
      conv => rhs; rw [hn, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega : (n + 1) % d - 1 < d), Nat.add_zero]
  -- Now sum `if p^j ∣ (n + 1) then 1 else 0` over `j = 1 .. s` = `min s (padicVal p hp.1 (n + 1))`!
  have hcount : ∀ (s n : Nat),
      legendreSum p s (n + 1) = legendreSum p s n + min s (padicVal p hp.1 (n + 1)) := by
    intro s n
    have ⟨hd1, hd2⟩ := padicVal_dvd_self p hp.1 (n + 1) (Nat.succ_pos n)
    induction s with
    | zero => simp [legendreSum]
    | succ s ih =>
      simp only [legendreSum, ih]
      have hpow_pos : 0 < p ^ (s + 1) := Nat.pow_pos (by have := hp.1; omega)
      rw [hdiv_step (p ^ (s + 1)) n hpow_pos]
      by_cases hle : s + 1 ≤ padicVal p hp.1 (n + 1)
      · have hdvd : p ^ (s + 1) ∣ (n + 1) :=
          Nat.dvd_trans ⟨p ^ (padicVal p hp.1 (n + 1) - (s + 1)), by rw [← Nat.pow_add]; congr 1; omega⟩ hd1
        simp only [hdvd, ↓reduceIte]; omega
      · have hnot : ¬ (p ^ (s + 1) ∣ (n + 1)) := by
          intro h
          have hge : padicVal p hp.1 (n + 1) + 1 ≤ s + 1 := by omega
          have hpow_dvd : p ^ (padicVal p hp.1 (n + 1) + 1) ∣ p ^ (s + 1) :=
            ⟨p ^ (s + 1 - (padicVal p hp.1 (n + 1) + 1)), by rw [← Nat.pow_add]; congr 1; omega⟩
          exact hd2 (Nat.dvd_trans hpow_dvd h)
        simp only [hnot, ↓reduceIte]; omega
  intro s n hlt
  rw [hcount s n]
  have ⟨hd1, _⟩ := padicVal_dvd_self p hp.1 (n + 1) (Nat.succ_pos n)
  have hle_pow : p ^ padicVal p hp.1 (n + 1) ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hd1
  have hv_lt : padicVal p hp.1 (n + 1) < s := by
    by_cases h : padicVal p hp.1 (n + 1) < s
    · exact h
    · have hge : s ≤ padicVal p hp.1 (n + 1) := by omega
      have hpow_le : p ^ s ≤ p ^ padicVal p hp.1 (n + 1) := Nat.pow_le_pow_right (by have := hp.1; omega) hge
      omega
  have hmin : min s (padicVal p hp.1 (n + 1)) = padicVal p hp.1 (n + 1) := by omega
  rw [hmin]
