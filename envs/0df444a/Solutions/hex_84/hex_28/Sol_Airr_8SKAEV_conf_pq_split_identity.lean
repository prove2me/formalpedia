-- Prove2me | solution 1 for Airr_8SKAEV.conf_pq_split_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:48:07.295135+00:00
-- url     : https://prove2.me/submissions/0b8a5df0-fd98-4c86-b8d7-4ae45d54d359

import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV

open Airr_8SKAEV

theorem solution (t : Nat) :
    let q := 4 * t + 1
    let mL := 9 * t + 2
    let mQ := 36 * t * t - 19 * t + 2
    4 * mL = 9 * q - 1 ∧
    4 * mQ + 37 * q = 9 * q * q + 36 ∧
    mQ + 9 * (q - 1) = q * mL := by
  intro q mL mQ
  have ht2 : 19 * t ≤ 36 * t * t + 2 := by
    cases t with
    | zero => decide
    | succ k =>
      have : 36 * (k + 1) * (k + 1) ≥ 36 * (k + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
  have hsub : 36 * t * t - 19 * t + 2 = (36 * t * t + 2) - 19 * t := by
    cases t with
    | zero => decide
    | succ k =>
      have : 36 * (k + 1) * (k + 1) ≥ 19 * (k + 1) := by
        have h1 : 36 * (k + 1) * (k + 1) ≥ 36 * (k + 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      omega
  have h1 : 4 * mL = 9 * q - 1 := by omega
  have hqq : 9 * q * q = 144 * t * t + 72 * t + 9 := by
    change 9 * (4 * t + 1) * (4 * t + 1) = 144 * t * t + 72 * t + 9
    have hmul : 9 * (4 * t + 1) * (4 * t + 1) = (36 * t + 9) * (4 * t) + (36 * t + 9) := by
      have h9 : 9 * (4 * t + 1) = 36 * t + 9 := by omega
      rw [h9, Nat.mul_add, Nat.mul_one]
    have h36 : (36 * t + 9) * (4 * t) = 144 * (t * t) + 36 * t := by
      rw [Nat.add_mul]
      have ha : 36 * t * (4 * t) = 144 * (t * t) := by
        rw [Nat.mul_assoc 36 t (4 * t), Nat.mul_left_comm t 4 t, ← Nat.mul_assoc 36 4 (t * t)]
      omega
    have h144 : 144 * t * t = 144 * (t * t) := Nat.mul_assoc 144 t t
    omega
  have hqmL : q * mL = 36 * t * t + 17 * t + 2 := by
    change (4 * t + 1) * (9 * t + 2) = 36 * t * t + 17 * t + 2
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul]
    have hb : 4 * t * (9 * t) = 36 * t * t := by
      rw [Nat.mul_assoc 4 t (9 * t), Nat.mul_left_comm t 9 t, ← Nat.mul_assoc, ← Nat.mul_assoc]
    omega
  have h2 : 4 * mQ + 37 * q = 9 * q * q + 36 := by
    rw [hqq]
    change 4 * (36 * t * t - 19 * t + 2) + 37 * (4 * t + 1) = 144 * t * t + 72 * t + 9 + 36
    have hc : 4 * (36 * t * t - 19 * t + 2) = 144 * t * t - 76 * t + 8 := by
      cases t with
      | zero => decide
      | succ k =>
        have h36 : 36 * (k + 1) * (k + 1) ≥ 19 * (k + 1) := by
          have := Nat.le_mul_of_pos_right (36 * (k + 1)) (Nat.succ_pos k)
          omega
        have h4m : 4 * (36 * (k + 1) * (k + 1) - 19 * (k + 1)) = 4 * (36 * (k + 1) * (k + 1)) - 4 * (19 * (k + 1)) :=
          Nat.mul_sub_left_distrib 4 _ _
        have h144 : 4 * (36 * (k + 1) * (k + 1)) = 144 * (k + 1) * (k + 1) := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc]
        omega
    rw [hc]
    have h76 : 76 * t ≤ 144 * t * t := by
      cases t with
      | zero => decide
      | succ k =>
        have hpos : 1 ≤ k + 1 := Nat.succ_pos k
        have hm := Nat.mul_le_mul_left (144 * (k + 1)) hpos
        rw [Nat.mul_one] at hm
        change 76 * (k + 1) ≤ 144 * (k + 1) * (k + 1)
        omega
    omega
  have h3 : mQ + 9 * (q - 1) = q * mL := by
    rw [hqmL]
    change 36 * t * t - 19 * t + 2 + 9 * (4 * t + 1 - 1) = 36 * t * t + 17 * t + 2
    have h19 : 19 * t ≤ 36 * t * t := by
      cases t with
      | zero => decide
      | succ k =>
        have := Nat.le_mul_of_pos_right (36 * (k + 1)) (Nat.succ_pos k)
        omega
    omega
  exact ⟨h1, h2, h3⟩
