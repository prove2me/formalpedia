-- Prove2me | solution 1 for UnconditionalPebbling.theorem_1_2_phi0_firstPos_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:04:27.477914+00:00
-- url     : https://prove2.me/submissions/8807cdad-822c-44a3-bfab-5be1a9b8a3d9

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV
import Theorems.hex_72.hex_ac.Thm_UnconditionalPebbling_firstPos_spec
import Theorems.hex_ca.hex_d2.Thm_UnconditionalPebbling_pebStep_total_dec
import Theorems.hex_f8.hex_79.Thm_UnconditionalPebbling_theorem_1_2_path_phi0_step

open UnconditionalPebbling

theorem solution {k : Nat} (hk : 1 ≤ k) {c c' : Config}
    (hs : PebStep (pathGraph k) c c') (htot' : 1 ≤ total k c') :
    phi0Scaled k c' + 3 * (2 ^ (k - 1) - 2 ^ (k - 1 - firstPos k c')) ≤
    phi0Scaled k c + 3 * (2 ^ (k - 1) - 2 ^ (k - 1 - firstPos k c)) := by
  have htot : 1 ≤ total k c := by have := pebStep_total_dec hs; omega
  obtain ⟨hflt, hfpos, hf0⟩ := firstPos_spec k hk c htot
  obtain ⟨hflt', hfpos', hf0'⟩ := firstPos_spec k hk c' htot'
  have hu_ge : firstPos k c ≤ hs.u := by
    by_cases hlt : hs.u < firstPos k c
    · have := hf0 hs.u hlt; have := hs.hge; omega
    · omega
  have hfp_le_v : firstPos k c' ≤ hs.v := by
    by_cases hgt : hs.v < firstPos k c'
    · have h0' := hf0' hs.v hgt
      have hm := hs.heq hs.v hs.hv
      have hne : hs.u ≠ hs.v := fun h => (pathGraph k).loopless hs.u (h ▸ hs.hadj)
      simp [moveCfg, hne.symm] at hm; omega
    · omega
  have hp_pow_le : ∀ a b, a ≤ b → b ≤ k - 1 → 2 ^ (k - 1 - b) ≤ 2 ^ (k - 1 - a) := by
    intro a b hab hbk
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  have hstep := theorem_1_2_path_phi0_step hs
  rcases hstep with ⟨hleft, hphi⟩ | ⟨hright, hphi⟩
  · -- Left move `v + 1 = u`: either `firstPos c < u` (so `≤ v`) or `firstPos c = u > v ≥ firstPos c'`!
    have hfp_le : firstPos k c' ≤ firstPos k c := by
      by_cases hfv : firstPos k c < hs.v
      · by_cases hgt : firstPos k c < firstPos k c'
        · have h0' := hf0' (firstPos k c) hgt
          have hstep_f := hs.heq (firstPos k c) hflt
          have hfu_ne : firstPos k c ≠ hs.u := by omega
          have hfv_ne : firstPos k c ≠ hs.v := by omega
          simp [moveCfg, hfu_ne, hfv_ne] at hstep_f; omega
        · omega
      · omega
    have hpow := hp_pow_le (firstPos k c') (firstPos k c) hfp_le (by omega)
    have hpow2 := hp_pow_le 0 (firstPos k c') (Nat.zero_le _) (by omega)
    have hpow3 := hp_pow_le 0 (firstPos k c) (Nat.zero_le _) (by omega)
    simp only [Nat.sub_zero] at hpow2 hpow3
    omega
  · -- Right move `u + 1 = v`: `firstPos c' ≤ v = u + 1`!
    by_cases hlt : firstPos k c < hs.u
    · have hfp_le : firstPos k c' ≤ firstPos k c := by
        by_cases hgt : firstPos k c < firstPos k c'
        · have h0' := hf0' (firstPos k c) hgt
          have hm := hs.heq (firstPos k c) hflt
          have h1 : firstPos k c ≠ hs.u := by omega
          have h2 : firstPos k c ≠ hs.v := by omega
          simp [moveCfg, h1, h2] at hm; omega
        · omega
      have hpow := hp_pow_le (firstPos k c') (firstPos k c) hfp_le (by omega)
      have hpow2 := hp_pow_le 0 (firstPos k c') (Nat.zero_le _) (by omega)
      have hpow3 := hp_pow_le 0 (firstPos k c) (Nat.zero_le _) (by omega)
      simp only [Nat.sub_zero] at hpow2 hpow3
      omega
    · have hfeq : firstPos k c = hs.u := by omega
      have hpow_v : 2 ^ (k - 1 - hs.v) ≤ 2 ^ (k - 1 - firstPos k c') :=
        hp_pow_le (firstPos k c') hs.v hfp_le_v (by have := hs.hv; omega)
      have hexp : 2 ^ (k - 1 - firstPos k c) = 2 * 2 ^ (k - 1 - hs.v) := by
        rw [hfeq]
        have : k - 1 - hs.u = (k - 1 - hs.v) + 1 := by have := hs.hv; omega
        rw [this, Nat.pow_succ, Nat.mul_comm]
      have hpow2 := hp_pow_le 0 (firstPos k c') (Nat.zero_le _) (by omega)
      have hpow3 := hp_pow_le 0 (firstPos k c) (Nat.zero_le _) (by omega)
      simp only [Nat.sub_zero] at hpow2 hpow3
      have hmul3 := Nat.mul_le_mul_left 3 hpow_v
      omega
