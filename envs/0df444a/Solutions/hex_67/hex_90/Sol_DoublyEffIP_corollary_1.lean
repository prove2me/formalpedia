-- Prove2me | solution 1 for DoublyEffIP.corollary_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T22:45:46.838078+00:00
-- url     : https://prove2.me/submissions/a763e9ad-ac72-42a2-97d3-ce8d89d5f76e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_53.hex_e7.Def_DoublyEffIP_InTISP
import Definitions.hex_5c.hex_b7.Def_DoublyEffIP_Protocol
import Definitions.hex_2b.hex_46.Def_DoublyEffIP_IsSoundIP
import Theorems.hex_b2.hex_c9.Thm_DoublyEffIP_theorem_5

section
set_option autoImplicit false

namespace DoublyEffIP.Dev.Cor1

theorem mono (prot : Protocol) (L : Set (List Bool)) (n T S σ : ℕ) (ℓB aB PB VB ℓB' aB' PB' VB' : ℝ)
    (h : IsSoundIP prot L n T S σ ℓB aB PB VB) (h1 : ℓB ≤ ℓB') (h2 : aB ≤ aB') (h3 : PB ≤ PB')
    (h4 : VB ≤ VB') : IsSoundIP prot L n T S σ ℓB' aB' PB' VB' := by
  unfold IsSoundIP at h ⊢
  obtain ⟨⟨t, ht, htB⟩, hl, ha, hx⟩ := h
  refine ⟨⟨t, ht, htB.trans h4⟩, hl.trans h1, ha.trans h2, ?_⟩
  intro x hxl
  obtain ⟨hv, hp, hc, hs⟩ := hx x hxl
  refine ⟨?_, ?_, hc, hs⟩
  · intro qs as
    obtain ⟨t, fin, hh, htv⟩ := hv qs as
    exact ⟨t, fin, hh, htv.trans h4⟩
  · intro qs
    obtain ⟨as, t, hs1, hs2⟩ := hp qs
    exact ⟨as, t, hs1.trans h3, hs2⟩

theorem logb_le_self (S : ℕ) : Real.logb 2 ((S : ℝ) + 2) ≤ (S : ℝ) + 2 := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
  have h := Nat.lt_two_pow_self (n := S + 2)
  have h' : ((S + 2 : ℕ) : ℝ) < ((2 ^ (S + 2) : ℕ) : ℝ) := by exact_mod_cast h
  have e : (2:ℝ) ^ ((S:ℝ) + 2) = ((2 ^ (S + 2) : ℕ) : ℝ) := by
    rw [show ((S:ℝ) + 2) = ((S + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    push_cast; rfl
  rw [e]; push_cast at h' ⊢; linarith

theorem key (c d cS : ℕ) (hd : 1 ≤ d) (hcS : 1 ≤ cS) (T S n σ : ℕ)
    (hT : (T : ℝ) ≤ (2:ℝ) ^ ((d:ℝ) * Real.logb 2 ((n : ℝ) + 2) ^ 2))
    (hS : S ≤ cS * (n + 1) ^ cS) :
    (c : ℝ) * (2 : ℝ) ^ ((c : ℝ) * Real.sqrt (Real.logb 2 ((T : ℝ) + 2))) *
        ((σ : ℝ) + Real.logb 2 ((S : ℝ) + 2) + 1) ^ c ≤
      ((c * 2 ^ (2 * c + c * d) * (cS + 3) ^ c : ℕ) : ℝ) *
        ((n : ℝ) + σ + 1) ^ (c * d + cS * c) := by
  set N : ℝ := (n : ℝ) + σ + 1 with hN
  have hN1 : 1 ≤ N := by rw [hN]; have : (0:ℝ) ≤ n := Nat.cast_nonneg _; have : (0:ℝ) ≤ σ := Nat.cast_nonneg _; linarith
  set L : ℝ := Real.logb 2 ((n : ℝ) + 2) with hL
  have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) (by have : (0:ℝ) ≤ n := Nat.cast_nonneg _; linarith)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  -- log T bound
  have hpow1 : (1:ℝ) ≤ (2:ℝ) ^ ((d:ℝ) * L ^ 2) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hlogT : Real.logb 2 ((T:ℝ) + 2) ≤ (d:ℝ) * L ^ 2 + 2 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_add (by norm_num)]
    have : (2:ℝ) ^ (2:ℝ) = 4 := by norm_num
    rw [this]; linarith
  have hsq : Real.sqrt (Real.logb 2 ((T:ℝ) + 2)) ≤ (d:ℝ) * L + 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg hL0 hL0, mul_nonneg (sub_nonneg.2 hd') hL0, mul_nonneg (mul_nonneg (sub_nonneg.2 hd') hL0) hL0]
  have hA : (2 : ℝ) ^ ((c : ℝ) * Real.sqrt (Real.logb 2 ((T : ℝ) + 2))) ≤
      (2:ℝ) ^ (2 * c) * ((n:ℝ) + 2) ^ (c * d) := by
    calc (2 : ℝ) ^ ((c : ℝ) * Real.sqrt (Real.logb 2 ((T : ℝ) + 2)))
        ≤ (2:ℝ) ^ ((c:ℝ) * ((d:ℝ) * L + 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))
      _ = (2:ℝ) ^ (L * ((c * d : ℕ) : ℝ) + ((2 * c : ℕ) : ℝ)) := by
          congr 1; push_cast; ring
      _ = (2:ℝ) ^ (2 * c) * ((n:ℝ) + 2) ^ (c * d) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num), hL,
            Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast,
            Real.rpow_natCast]; ring
  have hn2 : (n:ℝ) + 2 ≤ 2 * N := by rw [hN]; have : (0:ℝ) ≤ σ := Nat.cast_nonneg _; have : (0:ℝ) ≤ n := Nat.cast_nonneg _; linarith
  have hA2 : (2 : ℝ) ^ ((c : ℝ) * Real.sqrt (Real.logb 2 ((T : ℝ) + 2))) ≤
      (2:ℝ) ^ (2 * c + c * d) * N ^ (c * d) := by
    refine hA.trans ?_
    calc (2:ℝ) ^ (2 * c) * ((n:ℝ) + 2) ^ (c * d) ≤ (2:ℝ) ^ (2 * c) * (2 * N) ^ (c * d) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn2 _) (by positivity)
      _ = (2:ℝ) ^ (2 * c + c * d) * N ^ (c * d) := by rw [mul_pow, pow_add]; ring
  -- S bound
  have hSr : (S:ℝ) ≤ cS * N ^ cS := by
    have h1 : (S:ℝ) ≤ cS * ((n:ℝ) + 1) ^ cS := by exact_mod_cast hS
    refine h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (Nat.cast_nonneg _))
    rw [hN]; have : (0:ℝ) ≤ σ := Nat.cast_nonneg _; linarith
  have hNc : N ≤ N ^ cS := le_self_pow₀ hN1 (by omega)
  have h1c : (1:ℝ) ≤ N ^ cS := one_le_pow₀ hN1
  have hB : (σ : ℝ) + Real.logb 2 ((S : ℝ) + 2) + 1 ≤ ((cS : ℝ) + 3) * N ^ cS := by
    have := logb_le_self S
    have hσ : (σ:ℝ) + 1 ≤ N := by rw [hN]; have : (0:ℝ) ≤ n := Nat.cast_nonneg _; linarith
    nlinarith
  have hB0 : 0 ≤ (σ : ℝ) + Real.logb 2 ((S : ℝ) + 2) + 1 := by
    have : 0 ≤ Real.logb 2 ((S : ℝ) + 2) := Real.logb_nonneg (by norm_num) (by have : (0:ℝ) ≤ S := Nat.cast_nonneg _; linarith)
    have : (0:ℝ) ≤ σ := Nat.cast_nonneg _
    linarith
  have hB2 : ((σ : ℝ) + Real.logb 2 ((S : ℝ) + 2) + 1) ^ c ≤ ((cS:ℝ) + 3) ^ c * N ^ (cS * c) := by
    calc _ ≤ (((cS : ℝ) + 3) * N ^ cS) ^ c := pow_le_pow_left₀ hB0 hB _
      _ = _ := by rw [mul_pow, ← pow_mul]
  have hc0 : (0:ℝ) ≤ c := Nat.cast_nonneg _
  calc (c : ℝ) * (2 : ℝ) ^ ((c : ℝ) * Real.sqrt (Real.logb 2 ((T : ℝ) + 2))) *
        ((σ : ℝ) + Real.logb 2 ((S : ℝ) + 2) + 1) ^ c
      ≤ (c:ℝ) * ((2:ℝ) ^ (2 * c + c * d) * N ^ (c * d)) * (((cS:ℝ) + 3) ^ c * N ^ (cS * c)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hA2 hc0) hB2 (by positivity) (by positivity)
    _ = _ := by push_cast; rw [pow_add N (c*d) (cS*c)]; ring

end DoublyEffIP.Dev.Cor1

namespace DoublyEffIP
open Dev.Cor1

theorem chk_corollary_1 (T S : ℕ → ℕ) (hT : ∀ n, n < T n)
    (hTup : ∃ c₀ : ℝ, ∀ n : ℕ, (T n : ℝ) ≤ (2 : ℝ) ^ (c₀ * Real.logb 2 ((n : ℝ) + 2) ^ 2))
    (hS : ∃ cS : ℕ, ∀ n : ℕ, S n ≤ cS * (n + 1) ^ cS) (L : Set (List Bool))
    (hL : InTISP L T S) :
    ∃ (prot : Protocol) (c : ℕ), ∀ σ n : ℕ,
      IsSoundIP prot L n (T n) (S n) σ
        ((c : ℝ) * ((n : ℝ) + (σ : ℝ) + 1) ^ c)
        ((S n : ℝ) * ((c : ℝ) * ((n : ℝ) + (σ : ℝ) + 1) ^ c))
        ((c : ℝ) * ((S n : ℝ) + (T n : ℝ) + (σ : ℝ) + 1) ^ c)
        ((S n : ℝ) ^ 2 * ((c : ℝ) * ((n : ℝ) + (σ : ℝ) + 1) ^ c)) := by
  obtain ⟨prot, c, h⟩ := theorem_5 T S hT L hL
  obtain ⟨c₀, hc₀⟩ := hTup
  obtain ⟨cS, hcS⟩ := hS
  set d : ℕ := ⌈|c₀|⌉₊ + 1 with hd
  have hdc : c₀ ≤ (d:ℝ) := by
    have := Nat.le_ceil |c₀|
    have := le_abs_self c₀
    rw [hd]; push_cast; linarith
  have hTd : ∀ n, (T n : ℝ) ≤ (2:ℝ) ^ ((d:ℝ) * Real.logb 2 ((n : ℝ) + 2) ^ 2) := fun n =>
    (hc₀ n).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hdc (by positivity)))
  have hSd : ∀ n, S n ≤ (cS + 1) * (n + 1) ^ (cS + 1) := fun n =>
    (hcS n).trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))
  set K : ℕ := c * 2 ^ (2 * c + c * d) * ((cS + 1) + 3) ^ c with hK
  set m : ℕ := c * d + (cS + 1) * c with hm
  set c' : ℕ := max (max K m) c with hc'
  refine ⟨prot, c', fun σ n => ?_⟩
  have hE := key c d (cS + 1) (by omega) (by omega) (T n) (S n) n σ (hTd n) (hSd n)
  have hN1 : (1:ℝ) ≤ (n:ℝ) + σ + 1 := by
    have : (0:ℝ) ≤ n := Nat.cast_nonneg _; have : (0:ℝ) ≤ σ := Nat.cast_nonneg _; linarith
  have hEc : (c : ℝ) * (2 : ℝ) ^ ((c : ℝ) * Real.sqrt (Real.logb 2 ((T n : ℝ) + 2))) *
        ((σ : ℝ) + Real.logb 2 ((S n : ℝ) + 2) + 1) ^ c ≤ (c' : ℝ) * ((n : ℝ) + σ + 1) ^ c' := by
    refine hE.trans (mul_le_mul ?_ (pow_le_pow_right₀ hN1 (by omega)) (by positivity) (by positivity))
    exact_mod_cast (le_max_left _ _).trans (le_max_left _ _)
  have hS0 : (0:ℝ) ≤ S n := Nat.cast_nonneg _
  refine mono prot L n (T n) (S n) σ _ _ _ _ _ _ _ _ (h σ n) hEc ?_ ?_ ?_
  · exact mul_le_mul_of_nonneg_left hEc hS0
  · have hc : (c:ℝ) ≤ c' := by exact_mod_cast le_max_right _ _
    have hb : (1:ℝ) ≤ (S n : ℝ) + (T n : ℝ) + σ + 1 := by
      have : (0:ℝ) ≤ T n := Nat.cast_nonneg _; have : (0:ℝ) ≤ σ := Nat.cast_nonneg _; linarith
    exact mul_le_mul hc (pow_le_pow_right₀ hb (le_max_right _ _)) (by positivity) (by positivity)
  · exact mul_le_mul_of_nonneg_left hEc (by positivity)

end DoublyEffIP
end

theorem solution : type_of% @DoublyEffIP.chk_corollary_1 := @DoublyEffIP.chk_corollary_1
