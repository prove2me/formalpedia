-- Prove2me | solution 1 for CyclePowerInertiaPhase.thm1_peak_ridge_zero_mode_even_parity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:27:44.166506+00:00
-- url     : https://prove2.me/submissions/2ea4b471-c904-4af2-8902-fce2375d8e15

import Definitions.hex_a3.hex_28.Def_CyclePowerInertiaPhaseCore_8VF9AH

open CyclePowerInertiaPhase

theorem solution (d u v t : Nat)
    (hd : d ≥ 2) (hu : u ≥ 1) (hv : v ≥ 1) (ht_lt : t < d) :
    let k := d * u + 1
    let m := 2 * k * v - u
    let n := d * m
    let j := t * m
    j + (k * j) / n = 2 * k * v * t := by
  intro k m n j
  have hm_pos : 0 < m := by
    have hk_ge : k ≥ u + 1 := by
      have : 2 * u ≤ d * u := Nat.mul_le_mul_right u hd
      omega
    have h2kv : 2 * k * v ≥ 2 * k := by
      have : 2 * k * 1 ≤ 2 * k * v := Nat.mul_le_mul_left (2 * k) hv
      omega
    omega
  have hkj : k * j = (t * u) * n + t * m := by
    have h1 : k * j = (d * u + 1) * (t * m) := rfl
    rw [h1, Nat.add_mul, Nat.one_mul]
    have h2 : d * u * (t * m) = t * u * (d * m) := by
      calc d * u * (t * m) = d * (u * (t * m)) := Nat.mul_assoc d u (t * m)
        _ = d * (t * (u * m)) := by rw [Nat.mul_left_comm u t m]
        _ = t * (d * (u * m)) := Nat.mul_left_comm d t (u * m)
        _ = t * (u * (d * m)) := by rw [Nat.mul_left_comm d u m]
        _ = (t * u) * (d * m) := (Nat.mul_assoc t u (d * m)).symm
    rw [h2]
  have htm_lt : t * m < n := by
    show t * m < d * m
    exact Nat.mul_lt_mul_of_pos_right ht_lt hm_pos
  have hn_pos : 0 < n := Nat.mul_pos (by omega : 0 < d) hm_pos
  have hdiv : (k * j) / n = t * u := by
    rw [hkj, Nat.add_comm, Nat.mul_comm (t * u) n, Nat.add_mul_div_left _ _ hn_pos,
        Nat.div_eq_of_lt htm_lt, Nat.zero_add]
  rw [hdiv]
  have hsub : m + u = 2 * k * v := by
    have hle : u ≤ 2 * k * v := by
      have h1 : 2 * u ≤ d * u := Nat.mul_le_mul_right u hd
      have h2 : 2 * k * 1 ≤ 2 * k * v := Nat.mul_le_mul_left (2 * k) hv
      omega
    exact Nat.sub_add_cancel hle
  calc t * m + t * u = t * (m + u) := (Nat.mul_add t m u).symm
    _ = t * (2 * k * v) := by rw [hsub]
    _ = 2 * k * v * t := Nat.mul_comm t (2 * k * v)
