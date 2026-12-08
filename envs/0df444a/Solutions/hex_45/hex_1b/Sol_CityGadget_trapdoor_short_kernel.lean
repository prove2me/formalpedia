-- Prove2me | solution 1 for CityGadget.trapdoor_short_kernel
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:48.80134+00:00
-- url     : https://prove2.me/submissions/f920743e-336a-4731-aa22-a8487a8241f1

import Mathlib
import Definitions.hex_f0.hex_e3.Def_CityGadget

namespace CityGadget

open Matrix

/-! ### Shared algebra -/

lemma s_castMat_trapT {n k mbar : ℕ} (R : Matrix (Fin mbar) (Fin n × Fin k) ℤ) :
    castMat k (trapT R) = Matrix.fromRows (castMat k R) 1 := by
  ext (i | p) j
  · simp [castMat, trapT]
  · simp [castMat, trapT, Matrix.one_apply]

lemma s_trapdoor_identity {n k mbar : ℕ} (Abar : Matrix (Fin n) (Fin mbar) (Zq k))
    (R : Matrix (Fin mbar) (Fin n × Fin k) ℤ) (H : Matrix (Fin n) (Fin n) (Zq k)) :
    trapA Abar R H * castMat k (trapT R) = H * G n k := by
  rw [s_castMat_trapT, trapA, Matrix.fromCols_mul_fromRows]
  simp

lemma s_castVec_mulVec {ι κ : Type*} [Fintype κ] (k : ℕ) (M : Matrix ι κ ℤ) (z : κ → ℤ) :
    castVec k (M *ᵥ z) = castMat k M *ᵥ castVec k z := by
  ext i
  simp [castVec, castMat, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]

lemma s_bits_sum (m : ℕ) : ∀ k : ℕ,
    ∑ j ∈ Finset.range k, 2 ^ j * (if m.testBit j then 1 else 0) = m % 2 ^ k
  | 0 => by simp [Nat.mod_one]
  | k + 1 => by
    rw [Finset.sum_range_succ, s_bits_sum m k, Nat.mod_pow_succ,
      Nat.testBit_eq_decide_div_mod_eq]
    congr 2
    rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with h | h <;> simp [h]

lemma s_G_mulVec {n k : ℕ} (z : Fin n × Fin k → Zq k) (i : Fin n) :
    (G n k *ᵥ z) i = ∑ j : Fin k, (2 : Zq k) ^ (j : ℕ) * z (i, j) := by
  simp only [Matrix.mulVec, dotProduct, G, gvec, Fintype.sum_prod_type, ite_mul, zero_mul]
  simp [Finset.sum_ite_eq]

lemma s_gadget_bitDecomp {n k : ℕ} (u : Fin n → Zq k) :
    G n k *ᵥ castVec k (bitDecomp u) = u ∧
      ∀ p, bitDecomp u p = 0 ∨ bitDecomp u p = 1 := by
  refine ⟨?_, ?_⟩
  · ext i
    rw [s_G_mulVec]
    have h1 : ∀ j : Fin k, (2 : Zq k) ^ (j : ℕ) * castVec k (bitDecomp u) (i, j)
        = ((2 ^ (j : ℕ) * (if (u i).val.testBit j then 1 else 0) : ℕ) : Zq k) := by
      intro j
      simp only [castVec, bitDecomp]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun j _ => h1 j), ← Nat.cast_sum,
      Fin.sum_univ_eq_sum_range (fun j => 2 ^ j * (if (u i).val.testBit j then 1 else 0)) k,
      s_bits_sum, Nat.mod_eq_of_lt (ZMod.val_lt (u i)), ZMod.natCast_zmod_val]
  · intro p
    simp only [bitDecomp]
    split_ifs <;> simp

lemma s_trapdoor_preimage {n k mbar : ℕ} (Abar : Matrix (Fin n) (Fin mbar) (Zq k))
    (R : Matrix (Fin mbar) (Fin n × Fin k) ℤ) (H Hinv : Matrix (Fin n) (Fin n) (Zq k))
    (hH : H * Hinv = 1) (u : Fin n → Zq k) :
    trapA Abar R H *ᵥ castVec k (trapPreimage R Hinv u) = u ∧
      (∀ i, |trapPreimage R Hinv u (Sum.inl i)| ≤ ∑ p, |R i p|) ∧
      (∀ p, trapPreimage R Hinv u (Sum.inr p) = 0 ∨
        trapPreimage R Hinv u (Sum.inr p) = 1) := by
  obtain ⟨hb1, hb2⟩ := s_gadget_bitDecomp (Hinv *ᵥ u)
  refine ⟨?_, ?_, ?_⟩
  · rw [trapPreimage, s_castVec_mulVec, Matrix.mulVec_mulVec, s_trapdoor_identity,
      ← Matrix.mulVec_mulVec, hb1, Matrix.mulVec_mulVec, hH, Matrix.one_mulVec]
  · intro i
    have : trapPreimage R Hinv u (Sum.inl i) = ∑ p, R i p * bitDecomp (Hinv *ᵥ u) p := by
      simp [trapPreimage, trapT, Matrix.mulVec, dotProduct]
    rw [this]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rcases hb2 p with h | h <;> simp [h]
  · intro p
    have : trapPreimage R Hinv u (Sum.inr p) = bitDecomp (Hinv *ᵥ u) p := by
      simp [trapPreimage, trapT, Matrix.fromRows_mulVec]
    rw [this]; exact hb2 p

lemma s_two_ne_zero {k : ℕ} (hk : 2 ≤ k) : (2 : Zq k) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod (2 ^ k)) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd (by norm_num) h2
  have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  omega

lemma s_trapdoor_short_kernel {n k mbar : ℕ} (Abar : Matrix (Fin n) (Fin mbar) (Zq k))
    (R : Matrix (Fin mbar) (Fin n × Fin k) ℤ) (H : Matrix (Fin n) (Fin n) (Zq k))
    (i : Fin n) (j : ℕ) (hj : j + 1 < k) :
    trapA Abar R H *ᵥ castVec k (trapKer R i j hj) = 0 ∧
      castVec k (trapKer R i j hj) ≠ 0 ∧
      (∀ a, |trapKer R i j hj (Sum.inl a)| ≤
        2 * |R a (i, ⟨j, by omega⟩)| + |R a (i, ⟨j + 1, hj⟩)|) ∧
      (∀ p, |trapKer R i j hj (Sum.inr p)| ≤ 2) := by
  have hinr : ∀ p, trapKer R i j hj (Sum.inr p) = kerG i j hj p := by
    intro p; simp [trapKer, trapT, Matrix.fromRows_mulVec]
  have hinl : ∀ a, trapKer R i j hj (Sum.inl a) =
      2 * R a (i, ⟨j, by omega⟩) - R a (i, ⟨j + 1, hj⟩) := by
    intro a
    simp [trapKer, trapT, Matrix.mulVec, dotProduct, kerG, mul_sub,
      Finset.sum_sub_distrib, mul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hG : G n k *ᵥ castVec k (kerG i j hj) = 0 := by
      ext i'
      rw [s_G_mulVec]
      have : ∀ x : Fin k, (2 : Zq k) ^ (x : ℕ) * castVec k (kerG i j hj) (i', x) =
          (if x = ⟨j, by omega⟩ then (if i' = i then (2 : Zq k) ^ j * 2 else 0) else 0) -
          (if x = ⟨j + 1, hj⟩ then (if i' = i then (2 : Zq k) ^ (j + 1) else 0) else 0) := by
        intro x
        simp only [castVec, kerG, Prod.mk.injEq]
        by_cases h1 : i' = i <;> by_cases h2 : x = ⟨j, by omega⟩ <;>
          by_cases h3 : x = ⟨j + 1, hj⟩ <;> simp [h1, h2, h3]
      rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_sub_distrib]
      simp [pow_succ]
    rw [trapKer, s_castVec_mulVec, Matrix.mulVec_mulVec, s_trapdoor_identity,
      ← Matrix.mulVec_mulVec, hG, Matrix.mulVec_zero]
  · intro h
    have h1 := congrFun h (Sum.inr (i, ⟨j, by omega⟩))
    simp only [castVec, hinr, kerG, Pi.zero_apply] at h1
    have hne : ¬ ((i, (⟨j, by omega⟩ : Fin k)) = (i, (⟨j + 1, hj⟩ : Fin k))) := by
      simp [Fin.ext_iff]
    simp [hne] at h1
    exact s_two_ne_zero (by omega) h1
  · intro a
    rw [hinl]
    calc |2 * R a (i, ⟨j, by omega⟩) - R a (i, ⟨j + 1, hj⟩)|
        ≤ |2 * R a (i, ⟨j, by omega⟩)| + |R a (i, ⟨j + 1, hj⟩)| := abs_sub _ _
      _ = _ := by rw [abs_mul]; simp
  · intro p
    rw [hinr]
    simp only [kerG]
    split_ifs <;> simp

end CityGadget

open CityGadget Matrix in
theorem solution {n k mbar : ℕ} (Abar : Matrix (Fin n) (Fin mbar) (Zq k))
    (R : Matrix (Fin mbar) (Fin n × Fin k) ℤ) (H : Matrix (Fin n) (Fin n) (Zq k))
    (i : Fin n) (j : ℕ) (hj : j + 1 < k) :
    trapA Abar R H *ᵥ castVec k (trapKer R i j hj) = 0 ∧
      castVec k (trapKer R i j hj) ≠ 0 ∧
      (∀ a, |trapKer R i j hj (Sum.inl a)| ≤
        2 * |R a (i, ⟨j, by omega⟩)| + |R a (i, ⟨j + 1, hj⟩)|) ∧
      (∀ p, |trapKer R i j hj (Sum.inr p)| ≤ 2) :=
  CityGadget.s_trapdoor_short_kernel Abar R H i j hj
