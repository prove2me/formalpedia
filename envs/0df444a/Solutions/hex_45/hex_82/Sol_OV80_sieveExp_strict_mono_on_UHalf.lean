-- Prove2me | solution 1 for OV80.sieveExp_strict_mono_on_UHalf
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:20:26.571039+00:00
-- url     : https://prove2.me/submissions/60cbb6e9-8367-4663-9818-4955bbd41e18

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM
import Theorems.hex_48.hex_2d.Thm_OV80_lt_two_pow
import Theorems.hex_ed.hex_14.Thm_OV80_pow_v2_dvd
import Theorems.hex_8d.hex_a2.Thm_OV80_v2_add_of_pow_dvd

open OV80

theorem solution (m1 m2 : Nat)
    (h1 : InUHalf m1) (h2 : InUHalf m2) (hlt : m1 < m2) :
    sieveExp m1 < sieveExp m2 := by
  if h : sieveExp m1 < sieveExp m2 then
    exact h
  else
    exfalso
    have hge : 2 * m2 + v2 m2 ≤ 2 * m1 + v2 m1 := by
      unfold sieveExp at h; omega
    let d := m2 - m1
    have hd_pos : d > 0 := by omega
    have hd_lt_m2 : d < m2 := by have := h1.1; omega
    have hv1_ge : 2 * d + v2 m2 ≤ v2 m1 := by omega
    have hd_lt_pow : d < 2 ^ v2 m1 := by
      have h1' : d < 2 ^ d := lt_two_pow d
      have h2' : 2 ^ d ≤ 2 ^ v2 m1 :=
        Nat.le_of_dvd (Nat.two_pow_pos (v2 m1)) (Nat.pow_dvd_pow 2 (by omega))
      omega
    have hm2_eq : m1 + d = m2 := by omega
    have hv2_eq : v2 m2 = v2 d := by
      rw [← hm2_eq]
      exact v2_add_of_pow_dvd m1 d (v2 m1) hd_pos hd_lt_pow (pow_v2_dvd m1 (by have := h1.1; omega))
    have hge_d : 2 * d + v2 d ≤ v2 m1 := by rw [← hv2_eq]; exact hv1_ge
    have hdvd_m1 : 2 ^ (2 * d + v2 d) ∣ m1 :=
      Nat.dvd_trans (Nat.pow_dvd_pow 2 hge_d) (pow_v2_dvd m1 (by have := h1.1; omega))
    have hsub : m2 - d = m1 := by omega
    rw [← hsub] at hdvd_m1
    exact h2.2 d (by omega) hd_lt_m2 hdvd_m1
