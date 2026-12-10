-- Prove2me | solution 1 for TransitiveTournamentPGST.odd_to_even_preserves_euler_divisibility
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:22:52.926317+00:00
-- url     : https://prove2.me/submissions/9b59cce2-7df5-4d07-9502-9340af076006

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE
import Theorems.hex_ce.hex_d4.Thm_TransitiveTournamentPGST_oddLiftHalf_double_even
import Theorems.hex_3d.hex_91.Thm_TransitiveTournamentPGST_oddLiftHalf_double_odd

open TransitiveTournamentPGST

theorem solution (n q d : Nat)
    (hn : n % 2 = 1) (hq : q % 2 = 1)
    (hdiv : eulerDivisible n q d) :
    eulerDivisible (2 * n) q (2 * oddLiftHalf n d) := by
  unfold eulerDivisible at hdiv ⊢
  by_cases hd : d % 2 = 0
  · rw [oddLiftHalf_double_even n d hd]
    -- Need 4*n | q*(q-1)*d. Since d = 2*d', q*(q-1) is even, and (2*n) | q*(q-1)*d:
    -- Actually, n | q*(q-1)*(d/2) because 2*n | q*(q-1)*(2*(d/2)) => n | q*(q-1)*(d/2).
    -- Wait: q*(q-1) is even AND d is even, so 4 | q*(q-1)*d! Since gcd(4, n) = 1 and n | q*(q-1)*d, 4*n | q*(q-1)*d!
    have h4 : 4 ∣ q * (q - 1) * d := by
      have hq2 : 2 ∣ q * (q - 1) := by
        refine ⟨q * ((q - 1) / 2), ?_⟩
        have hq1 : q - 1 = 2 * ((q - 1) / 2) := by omega
        calc q * (q - 1) = q * (2 * ((q - 1) / 2)) := by rw [← hq1]
        _ = 2 * (q * ((q - 1) / 2)) := by rw [← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
      have hd2 : 2 ∣ d := Nat.dvd_of_mod_eq_zero hd
      rcases hq2 with ⟨a, ha⟩
      rcases hd2 with ⟨b, hb⟩
      refine ⟨a * b, ?_⟩
      rw [ha, hb]
      calc 2 * a * (2 * b) = 2 * (a * (2 * b)) := Nat.mul_assoc _ _ _
      _ = 2 * (2 * (a * b)) := by rw [← Nat.mul_assoc a 2 b, Nat.mul_comm a 2, Nat.mul_assoc 2 a b]
      _ = 4 * (a * b) := by rw [← Nat.mul_assoc]
    have hn_dvd : n ∣ q * (q - 1) * d := Nat.dvd_trans ⟨2, by rw [Nat.mul_comm]⟩ hdiv
    have hcop : Nat.Coprime 4 n := by
      have h2 : Nat.Coprime 2 n := by
        unfold Nat.Coprime
        rw [Nat.gcd_rec]
        simp [hn]
      have h4eq : (4 : Nat) = 2 ^ 2 := rfl
      rw [h4eq]
      exact h2.pow_left 2
    have h4n : (4 * n) ∣ q * (q - 1) * d := hcop.mul_dvd_of_dvd_of_dvd h4 hn_dvd
    have hrew : 2 * (2 * n) = 4 * n := by omega
    rw [hrew]
    exact h4n
  · have hd1 : d % 2 = 1 := by omega
    rw [oddLiftHalf_double_odd n d hn hd1]
    have h4 : 4 ∣ q * (q - 1) * (d + n) := by
      have hq2 : 2 ∣ q * (q - 1) := by
        refine ⟨q * ((q - 1) / 2), ?_⟩
        have hq1 : q - 1 = 2 * ((q - 1) / 2) := by omega
        calc q * (q - 1) = q * (2 * ((q - 1) / 2)) := by rw [← hq1]
        _ = 2 * (q * ((q - 1) / 2)) := by rw [← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
      have hdn2 : 2 ∣ (d + n) := by omega
      rcases hq2 with ⟨a, ha⟩
      rcases hdn2 with ⟨b, hb⟩
      refine ⟨a * b, ?_⟩
      rw [ha, hb]
      calc 2 * a * (2 * b) = 2 * (a * (2 * b)) := Nat.mul_assoc _ _ _
      _ = 2 * (2 * (a * b)) := by rw [← Nat.mul_assoc a 2 b, Nat.mul_comm a 2, Nat.mul_assoc 2 a b]
      _ = 4 * (a * b) := by rw [← Nat.mul_assoc]
    have hn_dvd1 : n ∣ q * (q - 1) * d := Nat.dvd_trans ⟨2, by rw [Nat.mul_comm]⟩ hdiv
    have hn_dvd2 : n ∣ q * (q - 1) * n := ⟨q * (q - 1), by rw [Nat.mul_comm]⟩
    have hn_dvd : n ∣ q * (q - 1) * (d + n) := by
      rw [Nat.mul_add]
      exact Nat.dvd_add hn_dvd1 hn_dvd2
    have hcop : Nat.Coprime 4 n := by
      have h2 : Nat.Coprime 2 n := by
        unfold Nat.Coprime
        rw [Nat.gcd_rec]
        simp [hn]
      have h4eq : (4 : Nat) = 2 ^ 2 := rfl
      rw [h4eq]
      exact h2.pow_left 2
    have h4n : (4 * n) ∣ q * (q - 1) * (d + n) := hcop.mul_dvd_of_dvd_of_dvd h4 hn_dvd
    have hrew : 2 * (2 * n) = 4 * n := by omega
    rw [hrew]
    exact h4n
