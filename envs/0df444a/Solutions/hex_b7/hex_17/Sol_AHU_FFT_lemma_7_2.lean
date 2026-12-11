-- Prove2me | solution 1 for AHU.FFT.lemma_7_2
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T00:16:07.259953+00:00
-- url     : https://prove2.me/submissions/3e062c84-b49a-4f7d-b11e-c7eadb5b98d3

import Mathlib
import Definitions.hex_17.hex_bd.Def_AHU_FFT_PrincipalRoot
import Definitions.hex_05.hex_34.Def_AHU_FFT_BitReverse

namespace AHU.FFT

theorem bitRev_succ (k j : ℕ) :
    bitRev (k+1) j = (if j.testBit 0 then 2^k else 0) + bitRev k (j/2) := by
  unfold bitRev
  rw [Finset.sum_range_succ']
  have hterm : ∀ i ∈ Finset.range k,
      (if j.testBit (i+1) then 2 ^ (k + 1 - 1 - (i + 1)) else 0)
        = (if (j/2).testBit i then 2 ^ (k - 1 - i) else 0) := by
    intro i hi
    rw [Nat.testBit_div_two]
    have h1 : k + 1 - 1 - (i + 1) = k - 1 - i := by
      simp only [Finset.mem_range] at hi; omega
    rw [h1]
  rw [Finset.sum_congr rfl hterm]
  simp only [Nat.sub_zero, Nat.add_sub_cancel]
  exact add_comm _ _

theorem bitRev_succ' (k j : ℕ) :
    bitRev (k+1) j = 2 * bitRev k j + (if j.testBit k then 1 else 0) := by
  unfold bitRev
  rw [Finset.sum_range_succ, Finset.mul_sum]
  have hterm : ∀ i ∈ Finset.range k,
      (if j.testBit i then 2 ^ (k + 1 - 1 - i) else 0)
        = 2 * (if j.testBit i then 2 ^ (k - 1 - i) else 0) := by
    intro i hi
    simp only [Finset.mem_range] at hi
    by_cases h : j.testBit i = true
    · rw [if_pos h, if_pos h]
      have : k + 1 - 1 - i = (k - 1 - i) + 1 := by omega
      rw [this, pow_succ]; ring
    · rw [if_neg h, if_neg h]
  rw [Finset.sum_congr rfl hterm]
  have hlast : k + 1 - 1 - k = 0 := by omega
  rw [hlast]
  by_cases h : j.testBit k = true <;> simp [h]

-- bit equations needed later
theorem bitRev_two_mul (k L : ℕ) : bitRev (k+1) (2*L) = bitRev k L := by
  rw [bitRev_succ]
  have h0 : (2*L).testBit 0 = false := by
    rw [Nat.testBit_zero]
    simp [Nat.mul_mod_right]
  rw [if_neg (by simp [h0] : ¬ (2*L).testBit 0 = true)]
  simp [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  -- check goal forms

theorem bitRev_eq_two_mul_of_lt {k L : ℕ} (hL : L < 2^k) :
    bitRev (k+1) L = 2 * bitRev k L := by
  rw [bitRev_succ']
  have : L.testBit k = false := Nat.testBit_eq_false_of_lt (by
    calc L < 2^k := hL
    _ = 2^k := rfl)
  rw [if_neg (by simp [this] : ¬ L.testBit k = true)]
  simp

theorem bitRev_add_one_of_even {k j : ℕ} (hk : 0 < k) (hj : j.testBit 0 = false) :
    bitRev k (j+1) = bitRev k j + 2^(k-1) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
  rw [bitRev_succ, bitRev_succ]
  have h0 : (j+1).testBit 0 = true := by
    rw [Nat.testBit_zero]
    have : j % 2 = 0 := by
      have hj' : j.testBit 0 = false := hj
      rw [Nat.testBit_zero] at hj'
      simp at hj' ⊢; omega
    rw [Nat.add_mod, this]; norm_num
  have hdiv : (j+1)/2 = j/2 := by
    have hj' : j.testBit 0 = false := hj
    rw [Nat.testBit_zero] at hj'
    have hmod : j % 2 = 0 := by simp at hj' ⊢; omega
    omega
  rw [if_pos h0, hdiv, if_neg (by simp [hj] : ¬ j.testBit 0 = true)]
  simp [add_comm]

theorem pow_bitRev_even_add_one {R : Type*} [CommRing R] {k : ℕ} (hk : 0 < k)
    (ω : R) (hζ : ω ^ (2^(k-1)) = -1) {j : ℕ} (hj : j.testBit 0 = false) :
    ω ^ (bitRev k (j+1)) = - (ω ^ (bitRev k j)) := by
  rw [bitRev_add_one_of_even hk hj, pow_add, hζ]
  ring

theorem two_mul_bitRev_two_mul {k L : ℕ} (hL : L < 2^k) :
    2 * bitRev (k+1) (2*L) = bitRev (k+1) L := by
  rw [bitRev_two_mul, bitRev_eq_two_mul_of_lt hL]

theorem zeta_neg_one {R : Type*} [CommRing R] {k : ℕ} (hk : 0 < k)
    (ω : R) (hω : IsPrincipalRoot ω (2^k)) (hn : IsUnit ((2^k : ℕ) : R)) :
    ω ^ (2^(k-1)) = -1 := by
  obtain ⟨hne, hpow, hsum⟩ := hω
  set n := 2^k with hn_def
  set ζ := ω ^ (2^(k-1)) with hζdef
  have hn1 : (2:ℕ) ∣ n := by
    rw [hn_def]; exact ⟨2^(k-1), by rw [← pow_succ']; congr 1; omega⟩
  have hζsq : ζ^2 = 1 := by
    rw [hζdef, ← pow_mul]
    have : 2^(k-1) * 2 = n := by
      have hk1 : k-1+1 = k := by omega
      calc 2^(k-1) * 2 = 2^((k-1)+1) := by rw [pow_succ']; ring
      _ = 2^k := by rw [hk1]
    rw [this]; exact hpow
  have hsum1 := hsum (2^(k-1)) (by
    have : 0 < 2^(k-1) := pow_pos (by norm_num) _
    omega) (by
    have h1 : 2^(k-1) < 2^k := by
      apply Nat.pow_lt_pow_right (by norm_num) (by omega)
    exact h1)
  -- sum_{j<n} ω^{j * 2^{k-1}} = sum over pairs j< n/2 of (ζ^j + ζ^j * ζ^{?}) careful: ω^{j*2^{k-1}} = (ω^{2^{k-1}})^j = ζ^j
  have hterm : ∀ j : ℕ, ω ^ (j * 2^(k-1)) = ζ ^ j := by
    intro j; rw [hζdef, ← pow_mul]; rw [mul_comm j]
  rw [Finset.sum_congr rfl (fun j _ => hterm j)] at hsum1
  -- split range n into evens odds style: sum_{j<2*a} ζ^j where a=2^{k-1}, = (1+ζ) * sum_{j<a} ζ^j since ζ^{j+a}=ζ^j*ζ
  have ha : n = 2 * 2^(k-1) := by
    rw [hn_def, ← pow_succ']; congr 1; omega
  have hperiod : ∀ a : ℕ, ∑ j ∈ Finset.range (2*a), ζ^j = (a : R) * (1+ζ) := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      have h2a : 2*(a+1) = (2*a+1)+1 := by ring
      rw [h2a, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have h1 : ζ^(2*a) = 1 := by
        rw [pow_mul]; rw [hζsq]; simp
      have h2 : ζ^(2*a+1) = ζ := by
        rw [pow_add, h1]; simp
      rw [h1, h2]
      push_cast
      ring
  have hsplit : ∑ j ∈ Finset.range n, ζ^j = ((2^(k-1) : ℕ) : R) * (1+ζ) := by
    rw [ha]; exact hperiod _
  have hprod0 : ((2^(k-1) : ℕ) : R) * (1+ζ) = 0 := by
    rw [← hsplit]; exact hsum1
  have hunitA : IsUnit ((2^(k-1) : ℕ) : R) := by
    have h2n : ((2^k : ℕ) : R) = ((2^(k-1) : ℕ) : R) * ((2:ℕ):R) := by
      have hk1 : k-1+1 = k := by omega
      have hnat : (2^k : ℕ) = 2^(k-1) * 2 := by
        calc (2^k : ℕ) = 2^((k-1)+1) := by rw [hk1]
        _ = 2^(k-1) * 2 := by rw [pow_succ']; ring
      rw [hnat]; simp [Nat.cast_mul]
    rw [h2n] at hn
    exact isUnit_of_mul_isUnit_left hn
  have h1ζ : 1 + ζ = 0 := by
    have := (IsUnit.mul_right_eq_zero hunitA).mp hprod0
    exact this
  -- ζ = -1
  have : ζ = -1 := by
    have h := h1ζ
    -- 1+ζ=0 -> ζ=-1
    calc ζ = (1+ζ) - 1 := by ring
    _ = -1 := by rw [h]; simp
  exact this


open Polynomial in
theorem lemma_7_2_aux {R : Type*} [CommRing R] (k : ℕ) (ω : R) (hω : IsPrincipalRoot ω (2^k))
    (hn : IsUnit ((2^k : ℕ) : R)) (m l : ℕ) (hm : m ≤ k) (hl : l < 2^k) (hdvd : 2^m ∣ l) :
    ∏ j ∈ Finset.Ico l (l + 2^m), (X - C (ω ^ bitRev k j)) =
      X ^ (2^m) - C (ω ^ bitRev k (l / 2^m)) := by
  induction m generalizing l with
  | zero =>
    have h2 : (2:ℕ)^0 = 1 := by norm_num
    rw [h2]
    have hl0 : l / 1 = l := by simp
    rw [hl0]
    have : Finset.Ico l (l+1) = {l} := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega
    rw [this]
    simp
  | succ m ih =>
    have ha_pos : 0 < 2^m := by positivity
    have h2m : 2^(m+1) = 2^m + 2^m := by rw [pow_succ]; ring
    have hm' : m ≤ k := by omega
    have hdvd_m : 2^m ∣ l := by exact dvd_trans (by exact ⟨2, by rw [pow_succ]⟩) hdvd
    have hdvd2 : 2^m ∣ l + 2^m := dvd_add hdvd_m (dvd_refl _)
    have hl_a : l < 2^k := hl
    have hl2_a : l + 2^m < 2^k + 2^m := by omega
    -- need l + 2^m < 2^k for IH on second half: since l is multiple of 2^{m+1} and l+2^{m+1} ≤ 2^k ? 
    -- l < 2^k and 2^{m+1} ∣ l, so l + 2^{m+1} ≤ 2^k if l≠? if l = 2^k - 2^{m+1} max... Actually l ≤ 2^k - 2^{m+1} OR l could be... multiples: l = q*2^{m+1} <2^k => q ≤ 2^{k-m-1}-1 if m<k, so l+2^{m+1} ≤2^k, strict < for second half start = l+2^m <2^k. Prove:
    have hlt2 : l + 2^m < 2^k := by
      obtain ⟨q, hq⟩ := hdvd
      have hqeq : l = 2^(m+1) * q := hq
      have hpow_eq : 2^k = 2^(m+1) * 2^(k-(m+1)) := by
        rw [← pow_add]; congr 1; omega
      have hq_lt : q < 2^(k-(m+1)) := by
        rw [hqeq, hpow_eq] at hl
        exact Nat.lt_of_mul_lt_mul_left hl
      have h1 : l + 2^m = 2^(m+1) * q + 2^m := by rw [hqeq]
      have h2 : 2^(m+1) * q + 2^m < 2^(m+1) * 2^(k-(m+1)) := by
        have hpos : 0 < 2^(m+1) := by positivity
        have hq1 : q + 1 ≤ 2^(k-(m+1)) := hq_lt
        have : 2^(m+1) * (q+1) ≤ 2^(m+1) * 2^(k-(m+1)) :=
          Nat.mul_le_mul_left _ hq1
        have heq : 2^(m+1) * (q+1) = 2^(m+1) * q + 2^m + 2^m := by
          rw [pow_succ]; ring
        omega
      rw [h1, hpow_eq]; exact h2
    -- split product
    have hsplit_prod : (∏ j ∈ Finset.Ico l (l + 2^(m+1)), (X - C (ω ^ bitRev k j)))
        = (∏ j ∈ Finset.Ico l (l + 2^m), (X - C (ω ^ bitRev k j)))
          * (∏ j ∈ Finset.Ico (l+2^m) (l + 2^(m+1)), (X - C (ω ^ bitRev k j))) := by
      rw [h2m]
      have hle1 : l ≤ l + 2^m := by omega
      have hle2 : l + 2^m ≤ l + (2^m + 2^m) := by omega
      have h := (Finset.prod_Ico_consecutive (fun j => ((X - C (ω ^ bitRev k j)) : Polynomial R)) hle1 hle2)
      exact h.symm
    have hsecond_start : l + (2^m + 2^m) = (l + 2^m) + 2^m := by ring
    rw [hsplit_prod]
    have ih1 := ih l hm' hl hdvd_m
    have ih2 := ih (l+2^m) hm' hlt2 hdvd2
    rw [ih1]
    have hprod2 : (∏ j ∈ Finset.Ico (l+2^m) (l + 2^(m+1)), (X - C (ω ^ bitRev k j)))
        = ∏ j ∈ Finset.Ico (l+2^m) ((l+2^m) + 2^m), (X - C (ω ^ bitRev k j)) := by
      congr 2
      rw [h2m]; ring
    rw [hprod2, ih2]
    -- now constants
    set L2 := l / 2^m with hL2def
    have hk_pos : 0 < k := by omega
    obtain ⟨q, hq⟩ := hdvd
    have hlq : l = 2^m * (2*q) := by
      rw [hq, pow_succ]; ring
    have hL2eq : L2 = 2*q := by
      rw [hL2def, hlq]
      exact Nat.mul_div_cancel_left _ ha_pos
    have hL2_even : L2.testBit 0 = false := by
      rw [hL2eq, Nat.testBit_zero]
      simp
    have hζ : ω ^ (2^(k-1)) = -1 := zeta_neg_one hk_pos ω hω hn
    have hneg : ω ^ bitRev k (L2+1) = - (ω ^ bitRev k L2) :=
      pow_bitRev_even_add_one hk_pos ω hζ hL2_even
    have hdiv2 : (l + 2^m) / 2^m = L2 + 1 := by
      rw [hL2def]
      obtain ⟨q', hq'⟩ := hdvd_m
      rw [hq']
      have : 2^m * q' + 2^m = 2^m * (q'+1) := by ring
      rw [this, Nat.mul_div_cancel_left _ ha_pos, Nat.mul_div_cancel_left _ ha_pos]
    rw [hdiv2, hneg]
    have hL1def : ∀ L1 : ℕ, 2^(m+1) * L1 = l → L1 = l / 2^(m+1) := by
      intro L1 hL1
      rw [← hL1]
      exact (Nat.mul_div_cancel_left L1 (by positivity : 0 < 2^(m+1))).symm
    set L1 := q with hL1def2
    have hL1 : l = 2^(m+1) * L1 := hq
    have hL2_of_L1 : L2 = 2*L1 := by
      rw [hL2def, hL1, pow_succ]
      have : 2^m * 2 * L1 = 2^m * (2*L1) := by ring
      rw [this]
      exact Nat.mul_div_cancel_left _ ha_pos
    have hL1_lt : L1 < 2^(k-1) := by
      have hpow_eq : 2^k = 2^(m+1) * 2^(k-(m+1)) := by
        rw [← pow_add]; congr 1; omega
      have h1 : 2^(m+1) * L1 < 2^(m+1) * 2^(k-(m+1)) := by
        rw [← hL1, ← hpow_eq]; exact hl
      have hL1_lt2 : L1 < 2^(k-(m+1)) := Nat.lt_of_mul_lt_mul_left h1
      have hle : 2^(k-(m+1)) ≤ 2^(k-1) := by
        apply Nat.pow_le_pow_right (by norm_num)
        omega
      omega
    have hbsq : (ω ^ bitRev k L2) * (ω ^ bitRev k L2) = ω ^ bitRev k L1 := by
      rw [← pow_add, hL2_of_L1]
      have hsq_exp : bitRev k (2*L1) + bitRev k (2*L1) = bitRev k L1 := by
        obtain ⟨k', hk'⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
        have hlt : L1 < 2^k' := by
          have hk_e : k-1 = k' := by omega
          rw [← hk_e]; exact hL1_lt
        have h := two_mul_bitRev_two_mul (k:=k') (L:=L1) hlt
        rw [← hk'] at h
        omega
      rw [hsq_exp]
    have hdivL1 : l / 2^(m+1) = L1 := by
      rw [hL1]
      exact Nat.mul_div_cancel_left _ (by positivity)
    have htarget : X ^ (2^(m+1)) - C (ω ^ bitRev k (l / 2^(m+1)))
        = (X ^ (2^m) - C (ω ^ bitRev k L2)) * (X ^ (2^m) - C (-(ω ^ bitRev k L2))) := by
      rw [hdivL1, ← hbsq, h2m]
      simp only [map_neg, C_mul]
      have hX : (X : Polynomial R) ^ (2^m + 2^m) = (X ^ (2^m)) * (X ^ (2^m)) := by
        rw [pow_add]
      rw [hX]
      ring
    rw [htarget]

end AHU.FFT

open Polynomial in
theorem solution {R : Type*} [CommRing R] (k : ℕ) (ω : R) (hω : AHU.FFT.IsPrincipalRoot ω (2 ^ k))
    (hn : IsUnit ((2 ^ k : ℕ) : R)) (m l : ℕ) (hm : m ≤ k) (hl : l < 2 ^ k) (hdvd : 2 ^ m ∣ l) :
    ∏ j ∈ Finset.Ico l (l + 2 ^ m), (X - C (ω ^ AHU.FFT.bitRev k j)) =
      X ^ (2 ^ m) - C (ω ^ AHU.FFT.bitRev k (l / 2 ^ m)) :=
  AHU.FFT.lemma_7_2_aux k ω hω hn m l hm hl hdvd
