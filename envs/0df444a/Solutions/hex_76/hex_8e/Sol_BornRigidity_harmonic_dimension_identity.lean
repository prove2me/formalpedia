-- Prove2me | solution 1 for BornRigidity.harmonic_dimension_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:34:08.803056+00:00
-- url     : https://prove2.me/submissions/1c384154-e6bf-4aba-ae14-8b2548bf264a

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA
import Theorems.hex_be.hex_4e.Thm_BornRigidity_choose_absorb

open BornRigidity

theorem solution (d k : Nat) (hd : d >= 2) (hk : k >= 1) :
    let a := choose (d + k - 1) k
    let b := choose (d + k - 2) (k - 1)
    let c := choose (d + k - 2) k
    (d - 1) * (d - 1) * (a * a - b * b) = (d - 1) * (d + 2 * k - 1) * (c * c) := by
  dsimp only
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  have h_n1 : d' + 2 + (k' + 1) - 1 = (d' + k' + 1) + 1 := by omega
  have h_n2 : d' + 2 + (k' + 1) - 2 = d' + k' + 1 := by omega
  have h_k1 : k' + 1 - 1 = k' := by omega
  have h_d1 : d' + 2 - 1 = d' + 1 := by omega
  have h_d2k : d' + 2 + 2 * (k' + 1) - 1 = d' + 2 * k' + 3 := by omega
  rw [h_n1, h_n2, h_k1, h_d1, h_d2k]
  have h_b_eq : (k' + 1) * choose (d' + k' + 1 + 1) (k' + 1) =
      (d' + k' + 1 + 1) * choose (d' + k' + 1) k' :=
    choose_absorb (d' + k' + 1) k'
  have h_pas : choose (d' + k' + 1 + 1) (k' + 1) =
      choose (d' + k' + 1) k' + choose (d' + k' + 1) (k' + 1) := rfl
  generalize ha : choose (d' + k' + 1 + 1) (k' + 1) = a at h_b_eq h_pas ⊢
  generalize hb : choose (d' + k' + 1) k' = b at h_b_eq h_pas ⊢
  generalize hc : choose (d' + k' + 1) (k' + 1) = c at h_pas ⊢
  have hdb : (d' + 1) * b = (k' + 1) * c := by
    have h1 : (k' + 1) * b + (k' + 1) * c = (d' + k' + 2) * b := by
      rw [← Nat.mul_add, ← h_pas]
      exact h_b_eq
    have h2 : (d' + k' + 2) * b = (d' + 1) * b + (k' + 1) * b := by
      rw [← Nat.add_mul]
      have : d' + 1 + (k' + 1) = d' + k' + 2 := by omega
      rw [this]
    omega
  have hda : (d' + 1) * a = (d' + k' + 2) * c := by
    rw [h_pas, Nat.mul_add, hdb, ← Nat.add_mul]
    have : k' + 1 + (d' + 1) = d' + k' + 2 := by omega
    rw [this]
  have hsq : (d' + 1) * (d' + 1) * (a * a - b * b) =
      ((d' + 1) * a) * ((d' + 1) * a) - ((d' + 1) * b) * ((d' + 1) * b) := by
    rw [Nat.mul_sub]
    have h1 : (d' + 1) * (d' + 1) * (a * a) = ((d' + 1) * a) * ((d' + 1) * a) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have h2 : (d' + 1) * (d' + 1) * (b * b) = ((d' + 1) * b) * ((d' + 1) * b) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rw [h1, h2]
  rw [hsq, hda, hdb]
  have h3 : ((d' + k' + 2) * c) * ((d' + k' + 2) * c) - ((k' + 1) * c) * ((k' + 1) * c) =
      ((d' + k' + 2) * (d' + k' + 2) - (k' + 1) * (k' + 1)) * (c * c) := by
    rw [Nat.sub_mul]
    have h1 : ((d' + k' + 2) * c) * ((d' + k' + 2) * c) = (d' + k' + 2) * (d' + k' + 2) * (c * c) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have h2 : ((k' + 1) * c) * ((k' + 1) * c) = (k' + 1) * (k' + 1) * (c * c) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rw [h1, h2]
  rw [h3]
  have hdiff : (d' + k' + 2) * (d' + k' + 2) - (k' + 1) * (k' + 1) = (d' + 1) * (d' + 2 * k' + 3) := by
    have hdk : d' + k' + 2 = (d' + 1) + (k' + 1) := by omega
    have hd2k : d' + 2 * k' + 3 = (d' + 1) + 2 * (k' + 1) := by omega
    rw [hdk, hd2k]
    have hl : ((d' + 1) + (k' + 1)) * ((d' + 1) + (k' + 1)) =
        (d' + 1) * (d' + 1) + 2 * ((d' + 1) * (k' + 1)) + (k' + 1) * (k' + 1) := by
      simp only [Nat.add_mul, Nat.mul_add]
      have hcomm : k' * d' = d' * k' := Nat.mul_comm k' d'
      rw [hcomm]
      omega
    have hr : (d' + 1) * ((d' + 1) + 2 * (k' + 1)) =
        (d' + 1) * (d' + 1) + 2 * ((d' + 1) * (k' + 1)) := by
      rw [Nat.mul_add]
      have : (d' + 1) * (2 * (k' + 1)) = 2 * ((d' + 1) * (k' + 1)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (d' + 1) 2, Nat.mul_assoc]
      rw [this]
    rw [hl, hr]
    omega
  rw [hdiff]
