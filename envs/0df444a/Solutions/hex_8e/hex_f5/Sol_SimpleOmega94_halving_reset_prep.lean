-- Prove2me | solution 1 for SimpleOmega94.halving_reset_prep
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T23:08:30.047299+00:00
-- url     : https://prove2.me/submissions/b40115cc-f842-48c5-ad3d-33d4b8c501bc

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Theorems.hex_77.hex_89.Thm_SimpleOmega94_halving_mixing
import Theorems.hex_8e.hex_09.Thm_SimpleOmega94_halving_colonies_and_bases
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Equiv.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94.HalvingResetPrep

/-! ## Section 1: Bitwise, `natToBits`/`bitsToNat`, and `applyRelCode` Helpers -/

private def xorVec {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (x i) (y i)

private def natToBits {n : ℕ} (m : ℕ) : Fin n → Bool :=
  fun i => Nat.testBit m i.1

private lemma bitsToNat_natToBits {n m : ℕ} (hm : m < 2 ^ n) :
    bitsToNat (natToBits (n := n) m) = m := by
  induction n generalizing m with
  | zero =>
    simp only [pow_zero] at hm; have : m = 0 := by omega
    subst this; simp [bitsToNat]
  | succ n ih =>
    unfold bitsToNat natToBits; rw [Fin.sum_univ_castSucc]
    have hdiv : m / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (by rw [pow_succ] at hm; exact hm)
    have hmod : m % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
    have hlo : (∑ i : Fin n, if Nat.testBit m i.1 then 2 ^ i.1 else 0) = m % 2 ^ n := by
      have htb : ∀ i : Fin n, Nat.testBit m i.1 = Nat.testBit (m % 2 ^ n) i.1 := fun i => by
        rw [Nat.testBit_mod_two_pow, decide_eq_true i.2, Bool.true_and]
      simp_rw [htb]; exact ih hmod
    have hhi : (if Nat.testBit m n then 2 ^ n else 0) = (m / 2 ^ n) * 2 ^ n := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hcases : m / 2 ^ n = 0 ∨ m / 2 ^ n = 1 := by generalize hq : m / 2 ^ n = q at hdiv ⊢; omega
      rcases hcases with h0 | h1
      · simp [h0]
      · simp [h1]
    simp only [Fin.val_castSucc, Fin.val_last]; rw [hlo, hhi]
    have hdm := Nat.div_add_mod m (2 ^ n); linarith

private lemma natToBits_bitsToNat {n : ℕ} (x : Fin n → Bool) :
    natToBits (bitsToNat x) = x := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    have hsplit : bitsToNat x = bitsToNat (fun j : Fin n => x j.castSucc) +
        (if x (Fin.last n) then 2 ^ n else 0) := by
      unfold bitsToNat; rw [Fin.sum_univ_castSucc]; rfl
    have hlt : bitsToNat (fun j : Fin n => x j.castSucc) < 2 ^ n := bitsToNat_lt _
    unfold natToBits; rw [hsplit]
    by_cases hi : i.1 < n
    · have htb : Nat.testBit (bitsToNat (fun j : Fin n => x j.castSucc) +
          (if x (Fin.last n) then 2 ^ n else 0)) i.1 =
          Nat.testBit (bitsToNat (fun j : Fin n => x j.castSucc)) i.1 := by
        cases hlast : x (Fin.last n)
        · simp
        · simp only [↓reduceIte]
          rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
          have hpow : 2 ^ n = 2 ^ i.1 * 2 ^ (n - i.1) := by rw [← pow_add]; congr 1; omega
          rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i.1)]
          have heven : 2 ^ (n - i.1) = 2 * 2 ^ (n - i.1 - 1) := by rw [← pow_succ']; congr 1; omega
          rw [heven, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.add_mul_mod_self_left]
      rw [htb]
      have hih := congrFun (ih (fun j : Fin n => x j.castSucc)) ⟨i.1, hi⟩
      exact hih.trans (congrArg x (Fin.ext rfl))
    · have hil : i = Fin.last n := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
      subst hil; simp only [Fin.val_last]
      cases hlast : x (Fin.last n)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; exact Nat.testBit_lt_two_pow hlt
      · simp only [↓reduceIte]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_div_right _ (Nat.two_pow_pos n),
            Nat.div_eq_of_lt hlt, zero_add]; rfl

private lemma bitsToNat_xorVec {n : ℕ} (x y : Fin n → Bool) :
    bitsToNat (xorVec x y) = bitsToNat x ^^^ bitsToNat y := by
  have hlt : bitsToNat x ^^^ bitsToNat y < 2 ^ n :=
    Nat.xor_lt_two_pow (bitsToNat_lt x) (bitsToNat_lt y)
  rw [← bitsToNat_natToBits hlt]; congr 1; funext i
  simp only [xorVec, natToBits, Nat.testBit_xor]
  rw [show Nat.testBit (bitsToNat x) i.1 = x i from congrFun (natToBits_bitsToNat x) i,
      show Nat.testBit (bitsToNat y) i.1 = y i from congrFun (natToBits_bitsToNat y) i]

private lemma shiftRight_xor_eq (a b k : ℕ) : (a ^^^ b) >>> k = (a >>> k) ^^^ (b >>> k) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp [Nat.testBit_shiftRight, Nat.testBit_xor]

private lemma shiftLeft_xor_eq (a b k : ℕ) : (a ^^^ b) <<< k = (a <<< k) ^^^ (b <<< k) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_xor]
  by_cases h : k ≤ i <;> simp [h]

private lemma mod_two_pow_xor_eq (a b k : ℕ) :
    (a ^^^ b) % 2 ^ k = (a % 2 ^ k) ^^^ (b % 2 ^ k) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor]
  by_cases h : i < k <;> simp [h]

private lemma bitsToNat_equiv_sum {μ : ℕ} {α : Type*} [AddCommMonoid α]
    (f : (Fin μ → Bool) → α) :
    (∑ x : Fin μ → Bool, f x) = ∑ x : Fin (2 ^ μ), f (natToBits x.1) := by
  let e : Fin (2 ^ μ) ≃ (Fin μ → Bool) :=
    { toFun := fun x => natToBits x.1
      invFun := fun x => ⟨bitsToNat x, bitsToNat_lt x⟩
      left_inv := fun x => Fin.ext (bitsToNat_natToBits x.2)
      right_inv := fun x => natToBits_bitsToNat x }
  exact (Equiv.sum_comp e f).symm

private def K_rc (sMax : ℕ) : ℕ := sMax + 1 + 2 ^ (sMax + 1)

private def applyRelCode (ϱ sMax j₁ p₁ τ_lo rc : ℕ) : Option (ℕ × ℕ) :=
  if rc ≤ sMax then
    if rc ≤ j₁ then
      some (j₁ - rc, (p₁ ^^^ (τ_lo >>> (ϱ - j₁))) >>> rc)
    else none
  else
    let m := rc - (sMax + 1) + 2
    let d := Nat.log 2 m
    let q := m - 2 ^ d
    if 1 ≤ d ∧ d ≤ sMax ∧ j₁ + d ≤ ϱ then
      let j₂ := j₁ + d
      some (j₂, ((p₁ <<< d) ^^^ q) ^^^ (τ_lo >>> (ϱ - j₂)))
    else none

private def relCodeOf (ϱ sMax j₁ j₂ p₂ τ_lo : ℕ) : ℕ :=
  if j₂ ≤ j₁ then j₁ - j₂
  else
    let d := j₂ - j₁
    let q := (p₂ ^^^ (τ_lo >>> (ϱ - j₂))) % 2 ^ d
    (sMax + 1) + (2 ^ d + q - 2)

private lemma applyRelCode_relCodeOf {ϱ sMax j₁ j₂ b₁ b₂ τ : ℕ}
    (hj₁ : j₁ ≤ ϱ) (hj₂ : j₂ ≤ ϱ)
    (hstep₁ : j₁ ≤ j₂ + sMax) (hstep₂ : j₂ ≤ j₁ + sMax)
    (hxor : b₂ % 2 ^ ϱ = (b₁ ^^^ τ) % 2 ^ ϱ) :
    let p₁ := (b₁ >>> (ϱ - j₁)) % 2 ^ j₁
    let p₂ := (b₂ >>> (ϱ - j₂)) % 2 ^ j₂
    let τ_lo := τ % 2 ^ ϱ
    relCodeOf ϱ sMax j₁ j₂ p₂ τ_lo < K_rc sMax ∧
    applyRelCode ϱ sMax j₁ p₁ τ_lo (relCodeOf ϱ sMax j₁ j₂ p₂ τ_lo) = some (j₂, p₂) := by
  intro p₁ p₂ τ_lo
  have htb_xor : ∀ k, k < ϱ → Nat.testBit b₂ k = xor (Nat.testBit b₁ k) (Nat.testBit τ k) := by
    intro k hk
    have h1 := congrArg (fun n => Nat.testBit n k) hxor
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, decide_eq_true hk, Bool.true_and] at h1
    exact h1
  unfold relCodeOf applyRelCode K_rc
  by_cases hle : j₂ ≤ j₁
  · rw [if_pos hle, if_pos (by omega : j₁ - j₂ ≤ sMax), if_pos (by omega : j₁ - j₂ ≤ j₁)]
    have hpow_pos : 1 ≤ 2 ^ (sMax + 1) := Nat.one_le_two_pow
    refine ⟨by omega, ?_⟩
    congr 1; refine Prod.ext (by omega) ?_
    apply Nat.eq_of_testBit_eq; intro k
    simp only [p₁, p₂, τ_lo, Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_mod_two_pow]
    by_cases hk : k < j₂
    · have hk1 : j₁ - j₂ + k < j₁ := by omega
      have hk2 : ϱ - j₁ + (j₁ - j₂ + k) < ϱ := by omega
      have hidx : ϱ - j₁ + (j₁ - j₂ + k) = ϱ - j₂ + k := by omega
      simp only [decide_eq_true hk, decide_eq_true hk1, decide_eq_true hk2, Bool.true_and]
      rw [hidx, htb_xor (ϱ - j₂ + k) (by omega)]
    · have hk1 : ¬(j₁ - j₂ + k < j₁) := by omega
      have hk2 : ¬(ϱ - j₁ + (j₁ - j₂ + k) < ϱ) := by omega
      simp [hk, hk1, hk2]
  · rw [if_neg hle]
    set d := j₂ - j₁
    set q := (p₂ ^^^ (τ_lo >>> (ϱ - j₂))) % 2 ^ d
    have hd1 : 1 ≤ d := by omega
    have hds : d ≤ sMax := by omega
    have hqlt : q < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
    have hpow2 : 2 ≤ 2 ^ d := Nat.le_self_pow (by omega) 2
    have hrc_gt : ¬(sMax + 1 + (2 ^ d + q - 2) ≤ sMax) := by omega
    have hpow_le : 2 ^ (d + 1) ≤ 2 ^ (sMax + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hrc_lt : sMax + 1 + (2 ^ d + q - 2) < sMax + 1 + 2 ^ (sMax + 1) := by
      have : 2 ^ d + q < 2 ^ (d + 1) := by rw [pow_succ]; omega
      omega
    rw [if_neg hrc_gt]
    have hm : sMax + 1 + (2 ^ d + q - 2) - (sMax + 1) + 2 = 2 ^ d + q := by omega
    have hlog : Nat.log 2 (2 ^ d + q) = d := by
      apply le_antisymm
      · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by rw [pow_succ]; omega))
      · exact Nat.le_log_of_pow_le (by omega) (by omega)
    dsimp only
    rw [hm, hlog]
    have hq_sub : 2 ^ d + q - 2 ^ d = q := by omega
    rw [hq_sub, if_pos ⟨hd1, hds, by omega⟩]
    refine ⟨hrc_lt, ?_⟩
    congr 1; refine Prod.ext (by omega) ?_
    apply Nat.eq_of_testBit_eq; intro k
    have hj_eq : j₁ + d = j₂ := by omega
    rw [hj_eq]
    simp only [p₁, p₂, q, τ_lo, Nat.testBit_xor, Nat.testBit_shiftLeft,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hk : k < j₂
    · have hk_top : ϱ - j₂ + k < ϱ := by omega
      simp only [decide_eq_true hk, decide_eq_true hk_top, Bool.true_and]
      by_cases hkd : k < d
      · have hnd : ¬(d ≤ k) := by omega
        simp only [decide_eq_true hkd, decide_eq_false hnd, Bool.false_and, Bool.true_and,
          Bool.false_xor]
        cases Nat.testBit b₂ (ϱ - j₂ + k) <;> cases Nat.testBit τ (ϱ - j₂ + k) <;> rfl
      · have hdk : d ≤ k := by omega
        have hk1 : k - d < j₁ := by omega
        have hidx : ϱ - j₁ + (k - d) = ϱ - j₂ + k := by omega
        simp only [decide_eq_false hkd, decide_eq_true hdk, decide_eq_true hk1,
          Bool.false_and, Bool.true_and, Bool.xor_false, hidx]
        rw [htb_xor (ϱ - j₂ + k) hk_top]
    · have hdk : d ≤ k := by omega
      have hnd : ¬(k < d) := by omega
      have hk1 : ¬(k - d < j₁) := by omega
      have hk_top : ¬(ϱ - j₂ + k < ϱ) := by omega
      simp [hk, hdk, hnd, hk1, hk_top]

/-! ## Section 2: Parameter Arithmetic & `D_full_out` Log Bound -/

private lemma pow_two_clog_le (n : ℕ) (hn : 1 ≤ n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  by_cases h1 : n = 1
  · subst h1; simp
  · have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by omega) (by omega)
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
      have := Nat.lt_clog_iff_pow_lt (by omega : 1 < 2) (x := n) (y := Nat.clog 2 n - 1)
      exact this.mp (by omega)
    have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

private lemma D_full_out_log_bound {Δ D_full : ℕ} (hΔ : 1 ≤ Δ) (hΔD : Δ ≤ D_full) :
    let s_c := 64 * Nat.clog 2 (2 * Δ)
    let K_1 := Δ * 2 ^ (s_c / 2)
    let y := Nat.clog 2 (16 * K_1 + 2)
    let Y := 2 ^ y
    let s_teth := 64 * Nat.clog 2 (4 * D_full)
    Nat.log 2 (2 * (D_full * K_rc s_teth * (Y + 1) + 3)) ≤ 270 * Nat.log 2 (2 * D_full) := by
  intro s_c K_1 y Y s_teth
  set L := Nat.log 2 (2 * D_full)
  have hL1 : 1 ≤ L := Nat.le_log_of_pow_le (by omega) (by omega)
  have h2D_lt : 2 * D_full < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) (2 * D_full)
  have hD_le : D_full ≤ 2 ^ L := by
    have : 2 * D_full ≤ 2 ^ (L + 1) := le_of_lt h2D_lt
    rw [pow_succ'] at this; omega
  have h4D_le : 4 * D_full ≤ 2 ^ (L + 2) := by
    calc 4 * D_full = 2 * (2 * D_full) := by ring
      _ ≤ 2 * 2 ^ (L + 1) := by omega
      _ = 2 ^ (L + 2) := by rw [← pow_succ']
  have hclog4 : Nat.clog 2 (4 * D_full) ≤ L + 2 := Nat.clog_le_of_le_pow h4D_le
  have hclog2Δ : Nat.clog 2 (2 * Δ) ≤ L + 1 :=
    Nat.clog_le_of_le_pow (le_trans (by omega) (le_of_lt h2D_lt))
  have hs_teth : s_teth ≤ 64 * (L + 2) := Nat.mul_le_mul_left 64 hclog4
  have hs_c_half : s_c / 2 ≤ 32 * (L + 1) := by
    dsimp only [s_c]; omega
  have hKrc_le : K_rc s_teth ≤ 2 ^ (s_teth + 3) := by
    unfold K_rc
    have hlin : s_teth + 1 ≤ 2 ^ (s_teth + 1) := le_of_lt (Nat.lt_two_pow_self)
    have hpow : 2 ^ (s_teth + 3) = 4 * 2 ^ (s_teth + 1) := by ring
    omega
  have hK1_le : K_1 ≤ 2 ^ (33 * L + 32) := by
    dsimp only [K_1]
    calc Δ * 2 ^ (s_c / 2)
        ≤ 2 ^ L * 2 ^ (32 * (L + 1)) :=
          Nat.mul_le_mul (le_trans hΔD hD_le) (Nat.pow_le_pow_right (by omega) hs_c_half)
      _ = 2 ^ (33 * L + 32) := by rw [← pow_add]; congr 1; omega
  have hY_le : Y ≤ 2 * (16 * K_1 + 2) := pow_two_clog_le (16 * K_1 + 2) (by omega)
  have hY1_le : Y + 1 ≤ 2 ^ (33 * L + 38) := by
    have hK1_pos : 1 ≤ K_1 := Nat.mul_pos hΔ (Nat.two_pow_pos _)
    have : Y + 1 ≤ 64 * K_1 := by omega
    calc Y + 1 ≤ 2 ^ 6 * 2 ^ (33 * L + 32) := by
            have h64 : 64 * K_1 ≤ 64 * 2 ^ (33 * L + 32) := Nat.mul_le_mul_left 64 hK1_le
            exact le_trans this h64
      _ = 2 ^ (33 * L + 38) := by rw [← pow_add]; congr 1; omega
  have hprod : D_full * K_rc s_teth * (Y + 1) ≤ 2 ^ (98 * L + 169) := by
    calc D_full * K_rc s_teth * (Y + 1)
        ≤ 2 ^ L * 2 ^ (s_teth + 3) * 2 ^ (33 * L + 38) :=
          Nat.mul_le_mul (Nat.mul_le_mul hD_le hKrc_le) hY1_le
      _ ≤ 2 ^ L * 2 ^ (64 * (L + 2) + 3) * 2 ^ (33 * L + 38) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
      _ = 2 ^ (98 * L + 169) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have hlt : 2 * (D_full * K_rc s_teth * (Y + 1) + 3) < 2 ^ (270 * L + 1) := by
    have h1 : 2 * (D_full * K_rc s_teth * (Y + 1) + 3) ≤ 2 ^ (98 * L + 171) := by
      have hp : 2 ^ (98 * L + 171) = 4 * 2 ^ (98 * L + 169) := by ring
      have hge4 : 4 ≤ 2 ^ (98 * L + 169) :=
        Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ 98 * L + 169)
      omega
    have h2 : 2 ^ (98 * L + 171) < 2 ^ (270 * L + 1) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hlt)

private lemma rpow_bad_bound_aux {W_det K_1 m_f : ℕ}
    (h1_nat : W_det * 9 ≤ 2 ^ m_f)
    (h2_nat : W_det * 1104 ≤ 2 ^ m_f)
    (h3_nat : W_det * (18 * K_1 ^ 2) ≤ 2 ^ m_f) :
    let F : ℕ := 2 ^ (8 * m_f)
    (W_det : ℝ) * (3 / (F : ℝ) + 368 * ((F : ℝ) ^ (-(7 : ℝ) / 8)) +
      6 * ((K_1 : ℝ) ^ 2) / (F : ℝ)) ≤ 1 := by
  intro F
  let M : ℝ := ((2 ^ m_f : ℕ) : ℝ)
  have hM_pos : (0 : ℝ) < M := by dsimp only [M]; positivity
  have hFn : F = (2 ^ m_f) ^ 8 := by dsimp only [F]; rw [pow_mul']
  have hF_eq : (F : ℝ) = M ^ (8 : ℕ) := by rw [hFn]; dsimp only [M]; push_cast; rfl
  have hF_pos : (0 : ℝ) < (F : ℝ) := by positivity
  have h2m_le_F : 2 ^ m_f ≤ F := Nat.pow_le_pow_right (by omega) (by omega)
  have hF_ge_M : M ≤ (F : ℝ) := Nat.cast_le.mpr h2m_le_F
  have h1 : (W_det : ℝ) * (3 / (F : ℝ)) ≤ 1 / 3 := by
    rw [mul_div_assoc', div_le_iff₀ hF_pos]
    have h1r : ((W_det * 9 : ℕ) : ℝ) ≤ M := Nat.cast_le.mpr h1_nat
    push_cast at h1r; linarith
  have h3 : (W_det : ℝ) * (6 * ((K_1 : ℝ) ^ 2) / (F : ℝ)) ≤ 1 / 3 := by
    rw [mul_div_assoc', div_le_iff₀ hF_pos]
    have h3r : ((W_det * (18 * K_1 ^ 2) : ℕ) : ℝ) ≤ M := Nat.cast_le.mpr h3_nat
    push_cast at h3r; linarith
  have hrpow : (F : ℝ) ^ (-(7 : ℝ) / 8) = (M ^ (7 : ℕ))⁻¹ := by
    rw [hF_eq, ← Real.rpow_natCast M 8, ← Real.rpow_mul (le_of_lt hM_pos)]
    have hexp : ((8 : ℕ) : ℝ) * (-(7 : ℝ) / 8) = -((7 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg (le_of_lt hM_pos), Real.rpow_natCast]
  have hM_ge1 : (1 : ℝ) ≤ M := by
    have h1 : ((1 : ℕ) : ℝ) ≤ M := Nat.cast_le.mpr Nat.one_le_two_pow
    simpa using h1
  have hM_le_M7 : M ≤ M ^ (7 : ℕ) := by
    calc M = M ^ (1 : ℕ) := (pow_one M).symm
      _ ≤ M ^ (7 : ℕ) := pow_le_pow_right₀ hM_ge1 (by omega)
  have h2 : (W_det : ℝ) * (368 * ((F : ℝ) ^ (-(7 : ℝ) / 8))) ≤ 1 / 3 := by
    rw [hrpow, ← div_eq_mul_inv, mul_div_assoc', div_le_iff₀ (by positivity)]
    have h2r : ((W_det * 1104 : ℕ) : ℝ) ≤ M := Nat.cast_le.mpr h2_nat
    push_cast at h2r; linarith
  linarith

section
attribute [local irreducible] Nat.clog
private lemma reset_param_bounds {a Δ ϱ B u : ℕ}
    (_ha : 2 ≤ a) (hΔ : 1 ≤ Δ) (_hu : 1 ≤ u) (huB : u ≤ B) :
    let s_c := 64 * Nat.clog 2 (2 * Δ)
    let K_1 := Δ * 2 ^ (s_c / 2)
    let y := Nat.clog 2 (16 * K_1 + 2)
    let Y := 2 ^ y
    let w₀ := y ^ a
    let h_rc := max 1 (Nat.clog 2 (K_rc s_c))
    let h_bad := max 1 (Nat.clog 2 (Δ * K_rc s_c))
    let W_det := 2 * h_bad + y + h_rc + 4
    let m_f := Nat.clog 2 (2 * Y ^ 2 * w₀ + 18 * W_det * K_1 ^ 2 + 1104 * W_det + 1)
    let fExp := 8 * m_f
    let F := 2 ^ fExp
    let C_out := (8 * F * B) / (Y * u) + 1
    let L_slices := (10 * F * B) / (Y * u * w₀) + 1
    F ≤ 2 ^ ϱ →
    1 ≤ y ∧ 16 * K_1 + 2 ≤ Y ∧ 1 ≤ w₀ ∧ Y ∣ 2 * F ∧ 2 * Y ^ 2 * w₀ ≤ F ∧
    1 ≤ fExp ∧ fExp ≤ ϱ ∧
    L_slices * Y * w₀ * u ≤ 11 * F * B ∧
    C_out * u * Y ≤ 9 * F * B ∧
    (W_det : ℝ) * (3 / (F : ℝ) + 368 * ((F : ℝ) ^ (-(7 : ℝ) / 8)) +
      6 * ((K_1 : ℝ) ^ 2) / (F : ℝ)) ≤ 1 := by
  intro s_c K_1 y Y w₀ h_rc h_bad W_det m_f fExp F C_out L_slices hFϱ
  have hK1_pos : 1 ≤ K_1 := Nat.mul_pos hΔ (Nat.two_pow_pos _)
  have hy_pos : 1 ≤ y := Nat.clog_pos (by omega) (by omega)
  have hY_ge : 16 * K_1 + 2 ≤ Y := Nat.le_pow_clog (by omega) _
  have hw0_pos : 1 ≤ w₀ := Nat.one_le_pow a y hy_pos
  have hW_pos : 1 ≤ W_det := by dsimp only [W_det]; omega
  set T_f := 2 * Y ^ 2 * w₀ + 18 * W_det * K_1 ^ 2 + 1104 * W_det + 1
  have hm_pos : 1 ≤ m_f := Nat.clog_pos (by omega) (by omega)
  have h2m_ge : T_f ≤ 2 ^ m_f := Nat.le_pow_clog (by omega) T_f
  have hf_pos : 1 ≤ fExp := by dsimp only [fExp]; omega
  have hf_le : fExp ≤ ϱ := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hFϱ
  have h2m_le_F : 2 ^ m_f ≤ F := Nat.pow_le_pow_right (by omega) (by dsimp only [fExp]; omega)
  have h2Y2w : 2 * Y ^ 2 * w₀ ≤ F := le_trans (by omega) h2m_le_F
  have hY_le_F : Y ≤ F := by
    have : Y ≤ 2 * Y ^ 2 * w₀ := by
      have : Y ≤ Y * Y := Nat.le_mul_self Y
      have : Y * Y = Y ^ 2 := (sq Y).symm
      have : Y ^ 2 ≤ 2 * Y ^ 2 := by omega
      have : 2 * Y ^ 2 ≤ 2 * Y ^ 2 * w₀ := Nat.le_mul_of_pos_right _ hw0_pos
      omega
    omega
  have hy_le_f : y ≤ fExp := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hY_le_F
  have hY_dvd_F : Y ∣ F := Nat.pow_dvd_pow 2 hy_le_f
  have hY_dvd_2F : Y ∣ 2 * F := dvd_mul_of_dvd_right hY_dvd_F 2
  have hYwu_le_FB : Y * u * w₀ ≤ F * B := by
    have h1 : Y * w₀ ≤ F := by
      have : Y * w₀ ≤ 2 * Y ^ 2 * w₀ := by
        have : Y ≤ 2 * Y ^ 2 := by nlinarith
        exact Nat.mul_le_mul_right w₀ this
      omega
    calc Y * u * w₀ = (Y * w₀) * u := by ring
      _ ≤ F * B := Nat.mul_le_mul h1 huB
  have hL_le : L_slices * Y * w₀ * u ≤ 11 * F * B := by
    have hrew : L_slices * Y * w₀ * u =
        ((10 * F * B) / (Y * u * w₀)) * (Y * u * w₀) + Y * u * w₀ := by
      dsimp only [L_slices]; ring
    rw [hrew]
    have hdm : ((10 * F * B) / (Y * u * w₀)) * (Y * u * w₀) ≤ 10 * F * B :=
      Nat.div_mul_le_self _ _
    linarith
  have hYu_le_FB : u * Y ≤ F * B := by
    calc u * Y ≤ u * (Y * w₀) := Nat.mul_le_mul_left u (Nat.le_mul_of_pos_right Y hw0_pos)
      _ = Y * u * w₀ := by ring
      _ ≤ F * B := hYwu_le_FB
  have hC_le : C_out * u * Y ≤ 9 * F * B := by
    have hrew : C_out * u * Y = ((8 * F * B) / (Y * u)) * (Y * u) + u * Y := by
      dsimp only [C_out]; ring
    rw [hrew]
    have hdm : ((8 * F * B) / (Y * u)) * (Y * u) ≤ 8 * F * B := Nat.div_mul_le_self _ _
    linarith
  have hreal : (W_det : ℝ) * (3 / (F : ℝ) + 368 * ((F : ℝ) ^ (-(7 : ℝ) / 8)) +
      6 * ((K_1 : ℝ) ^ 2) / (F : ℝ)) ≤ 1 := by
    have h2_nat : W_det * 1104 ≤ 2 ^ m_f := by
      refine le_trans ?_ h2m_ge
      rw [Nat.mul_comm]
      exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
    have h1_nat : W_det * 9 ≤ 2 ^ m_f :=
      le_trans (Nat.mul_le_mul_left W_det (by decide : 9 ≤ 1104)) h2_nat
    have h3_nat : W_det * (18 * K_1 ^ 2) ≤ 2 ^ m_f := by
      refine le_trans ?_ h2m_ge
      have hcomm : W_det * (18 * K_1 ^ 2) = 18 * W_det * K_1 ^ 2 := by ring
      rw [hcomm]
      exact le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    exact rpow_bad_bound_aux (W_det := W_det) (K_1 := K_1) (m_f := m_f) h1_nat h2_nat h3_nat
  exact ⟨hy_pos, hY_ge, hw0_pos, hY_dvd_2F, h2Y2w, hf_pos, hf_le, hL_le, hC_le, hreal⟩
end

/-! ## Section 3: Pure-`ℕ` Equivalence with `halving_mixing` & `halving_colonies_and_bases` -/

private lemma find_option_elim_eq_match {α β : Type*} (o : Option α) (d : β) (f : α → β) :
    Option.elim o d f = match o with | some c => f c | none => d := by
  cases o <;> rfl

private lemma baseExpInitNat_eq_real {H μ ϱ fExp S_scale B : ℕ}
    (hS : 1 ≤ S_scale) (loadNat : Fin H → (Fin μ → Bool) → ℕ) (v : Fin H) :
    let load : Fin H → Fin (2 ^ μ) → ℝ := fun v x => (loadNat v (natToBits x.1) : ℝ) / (S_scale : ℝ)
    let sumL := ∑ x : Fin (2 ^ μ), loadNat v (natToBits x.1)
    ((List.range (ϱ + 1)).reverse.find? fun e =>
      decide (fExp ≤ e ∧ 2 ^ e * sumL ≤ 2 ^ fExp * S_scale * B * 2 ^ μ)).getD fExp =
    ((List.range (ϱ + 1)).reverse.find? fun e =>
      decide (fExp ≤ e ∧ ((2 ^ e : ℕ) : ℝ) * ((∑ x : Fin (2 ^ μ), load v x) / (2 ^ μ : ℝ)) ≤
        ((2 ^ fExp : ℕ) : ℝ) * (B : ℝ))).getD fExp := by
  intro load sumL
  congr 1; congr 1; funext e
  have hSpos : (0 : ℝ) < (S_scale : ℝ) := by positivity
  have h2μ : (0 : ℝ) < (2 ^ μ : ℝ) := by positivity
  have hsum : (∑ x : Fin (2 ^ μ), load v x) = (sumL : ℝ) / (S_scale : ℝ) := by
    dsimp only [load, sumL]
    rw [← Finset.sum_div]; push_cast; rfl
  rw [hsum, div_div, mul_div_assoc']
  apply decide_eq_decide.mpr
  apply and_congr_right
  intro _
  rw [div_le_iff₀ (mul_pos hSpos h2μ)]
  constructor
  · intro h
    have h' : ((2 ^ e * sumL : ℕ) : ℝ) ≤ ((2 ^ fExp * S_scale * B * 2 ^ μ : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h' ⊢; linarith
  · intro h
    have h' : ((2 ^ e * sumL : ℕ) : ℝ) ≤ ((2 ^ fExp * S_scale * B * 2 ^ μ : ℕ) : ℝ) := by
      push_cast at h ⊢; linarith
    exact_mod_cast h'

private lemma subLoad_gt_iff_nat {H μ ϱ F S_scale B : ℕ}
    (hS : 1 ≤ S_scale) (θPerm : Fin (2 ^ μ) → Fin (2 ^ μ))
    (loadNat : Fin H → (Fin μ → Bool) → ℕ) (v : Fin H) (j p : ℕ) :
    let load : Fin H → Fin (2 ^ μ) → ℝ := fun v x => (loadNat v (natToBits x.1) : ℝ) / (S_scale : ℝ)
    ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm x).1 >>> (ϱ - j) = p),
        loadNat v (natToBits x.1)) > 2 * F * S_scale * B) ↔
    ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm x).1 >>> (ϱ - j) = p),
        load v x) > 2 * (F : ℝ) * (B : ℝ)) := by
  intro load
  have hSpos : (0 : ℝ) < (S_scale : ℝ) := by positivity
  have hsum : (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm x).1 >>> (ϱ - j) = p),
      load v x) =
      ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm x).1 >>> (ϱ - j) = p),
        loadNat v (natToBits x.1) : ℕ) : ℝ) / (S_scale : ℝ) := by
    dsimp only [load]; rw [← Finset.sum_div]; push_cast; rfl
  rw [hsum, gt_iff_lt, gt_iff_lt, lt_div_iff₀ hSpos]
  constructor
  · intro h
    have h' : ((2 * F * S_scale * B : ℕ) : ℝ) <
        ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm x).1 >>> (ϱ - j) = p),
          loadNat v (natToBits x.1) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h' ⊢; linarith
  · intro h
    have h' : ((2 * F * S_scale * B : ℕ) : ℝ) <
        ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm x).1 >>> (ϱ - j) = p),
          loadNat v (natToBits x.1) : ℕ) : ℝ) := by push_cast at h ⊢; linarith
    exact_mod_cast h'

private lemma baseMarkTableNat_eq_real {H E μ ϱ F S_scale B : ℕ}
    (hS : 1 ≤ S_scale)
    (src dst : Fin E → Fin H) (shift : Fin E → (Fin μ → Bool)) (stepOf : Fin E → ℕ)
    (θVal : ℕ → ℕ) (hθ_lt : ∀ x : Fin (2 ^ μ), θVal x.1 < 2 ^ μ)
    (loadNat : Fin H → (Fin μ → Bool) → ℕ) :
    let θPerm : Fin (2 ^ μ) → Fin (2 ^ μ) := fun x => ⟨θVal x.1, hθ_lt x⟩
    let shiftFin : Fin E → Fin (2 ^ μ) := fun e => ⟨bitsToNat (shift e), bitsToNat_lt _⟩
    let load : Fin H → Fin (2 ^ μ) → ℝ := fun v x => (loadNat v (natToBits x.1) : ℝ) / (S_scale : ℝ)
    let subLoadNat (v : Fin H) (j p : ℕ) : ℕ :=
      ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal x.1 >>> (ϱ - j) = p),
        loadNat v (natToBits x.1)
    let subLoadR (v : Fin H) (j p : ℕ) : ℝ :=
      ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm x).1 >>> (ϱ - j) = p), load v x
    ∀ rem r' v p,
      Nat.rec (motive := fun _ => ℕ → Fin H → ℕ → Bool)
        (fun _ v p => decide (subLoadNat v ϱ p > 2 * F * S_scale * B))
        (fun rem prev r' v p =>
          if r' ≤ rem then prev r' v p
          else
            let j := ϱ - (rem + 1)
            decide (subLoadNat v j p > 2 * F * S_scale * B) ||
            prev rem v (2 * p) || prev rem v (2 * p + 1) ||
            (List.finRange E).any fun e =>
              let s := stepOf e
              if 1 ≤ s ∧ s ≤ rem + 1 then
                let τs := θVal (bitsToNat (shift e)) >>> (ϱ - (j + s))
                (List.range (2 ^ s)).any fun q =>
                  let p' := ((p <<< s) ^^^ q) ^^^ τs
                  (decide (src e = v) && prev (rem + 1 - s) (dst e) p') ||
                  (decide (dst e = v) && prev (rem + 1 - s) (src e) p')
              else false) rem r' v p =
      Nat.rec (motive := fun _ => ℕ → Fin H → ℕ → Bool)
        (fun _ v p => decide (subLoadR v ϱ p > 2 * (F : ℝ) * (B : ℝ)))
        (fun rem prev r' v p =>
          if r' ≤ rem then prev r' v p
          else
            let j := ϱ - (rem + 1)
            decide (subLoadR v j p > 2 * (F : ℝ) * (B : ℝ)) ||
            prev rem v (2 * p) || prev rem v (2 * p + 1) ||
            (List.finRange E).any fun e =>
              let s := stepOf e
              if 1 ≤ s ∧ s ≤ rem + 1 then
                let τs := (θPerm (shiftFin e)).1 >>> (ϱ - (j + s))
                (List.range (2 ^ s)).any fun q =>
                  let p' := ((p <<< s) ^^^ q) ^^^ τs
                  (decide (src e = v) && prev (rem + 1 - s) (dst e) p') ||
                  (decide (dst e = v) && prev (rem + 1 - s) (src e) p')
              else false) rem r' v p := by
  intro θPerm shiftFin load subLoadNat subLoadR rem
  induction rem with
  | zero =>
    intro r' v p
    exact decide_eq_decide.mpr (subLoad_gt_iff_nat hS θPerm loadNat v ϱ p)
  | succ rem ih =>
    intro r' v p
    dsimp only
    by_cases hle : r' ≤ rem
    · rw [if_pos hle, if_pos hle]; exact ih r' v p
    · rw [if_neg hle, if_neg hle]
      have hd : decide (subLoadNat v (ϱ - (rem + 1)) p > 2 * F * S_scale * B) =
          decide (subLoadR v (ϱ - (rem + 1)) p > 2 * (F : ℝ) * (B : ℝ)) :=
        decide_eq_decide.mpr (subLoad_gt_iff_nat hS θPerm loadNat v (ϱ - (rem + 1)) p)
      rw [hd, ih rem v (2 * p), ih rem v (2 * p + 1)]
      congr 1
      refine congrArg (List.any (List.finRange E)) (funext fun e => ?_)
      split_ifs with hs
      · refine congrArg (List.any (List.range (2 ^ stepOf e))) (funext fun q => ?_)
        have hτ : θVal (bitsToNat (shift e)) = (θPerm (shiftFin e)).1 := rfl
        rw [hτ, ih (rem + 1 - stepOf e) (dst e), ih (rem + 1 - stepOf e) (src e)]
      · rfl

private lemma capE_eq_div {H E μ K_1 F B : ℕ}
    (hK1 : 1 ≤ K_1) (eV : Fin H → ℕ) (heV_le : ∀ v, eV v ≤ μ)
    (src dst : Fin E → Fin H) (isActEdge : Fin E → Bool)
    (width : Fin E → (Fin μ → Bool) → ℕ) (e : Fin E) :
    let eMin := min (eV (src e)) (eV (dst e))
    let edgeW (e : Fin E) (x : Fin (2 ^ μ)) : ℝ :=
      if isActEdge e then (width e (natToBits x.1) : ℝ) else 0
    let sumW := ∑ x : Fin (2 ^ μ), if isActEdge e then width e (natToBits x.1) else 0
    let numCap := sumW * K_1 + 2 ^ (μ - eMin) * F * B
    let denCap := 2 ^ (μ - eMin) * K_1
    ((∑ x : Fin (2 ^ μ), edgeW e x) / (2 ^ μ : ℝ)) *
        ((min (2 ^ eV (src e)) (2 ^ eV (dst e)) : ℕ) : ℝ) +
        ((F : ℝ) * (B : ℝ)) / (K_1 : ℝ) =
      (numCap : ℝ) / (denCap : ℝ) := by
  intro eMin edgeW sumW numCap denCap
  have hmin : min (2 ^ eV (src e)) (2 ^ eV (dst e)) = 2 ^ eMin := by
    dsimp only [eMin]
    by_cases h : eV (src e) ≤ eV (dst e)
    · rw [min_eq_left h, min_eq_left (Nat.pow_le_pow_right (by omega) h)]
    · rw [min_eq_right (le_of_not_ge h), min_eq_right (Nat.pow_le_pow_right (by omega) (le_of_not_ge h))]
  have heMin_le : eMin ≤ μ := le_trans (min_le_left _ _) (heV_le (src e))
  have hpow : (2 ^ μ : ℝ) = (2 ^ (μ - eMin) : ℝ) * (2 ^ eMin : ℝ) := by
    rw [← pow_add]; congr 1; omega
  have hsum : (∑ x : Fin (2 ^ μ), edgeW e x) = (sumW : ℝ) := by
    dsimp only [edgeW, sumW]; push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    cases isActEdge e <;> simp
  rw [hmin, hsum]
  have h2m : (0 : ℝ) < (2 ^ (μ - eMin) : ℝ) := by positivity
  have h2e : (0 : ℝ) < (2 ^ eMin : ℝ) := by positivity
  have hK : (0 : ℝ) < (K_1 : ℝ) := by positivity
  dsimp only [numCap, denCap]
  push_cast
  rw [hpow]
  field_simp

/-! ## Section 4: `baseMarkNat` Invariants & Unmarked Depth `jUnm` Smoothness -/

private lemma baseMarkTableNat_self {H E μ ϱ F S_scale B : ℕ}
    (src dst : Fin E → Fin H) (shift : Fin E → (Fin μ → Bool)) (stepOf : Fin E → ℕ)
    (θVal : ℕ → ℕ) (loadNat : Fin H → (Fin μ → Bool) → ℕ) :
    let subLoadNat (v : Fin H) (j p : ℕ) : ℕ :=
      ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal x.1 >>> (ϱ - j) = p),
        loadNat v (natToBits x.1)
    let tbl : ℕ → ℕ → Fin H → ℕ → Bool :=
      Nat.rec
        (fun _ v p => decide (subLoadNat v ϱ p > 2 * F * S_scale * B))
        (fun rem prev r' v p =>
          if r' ≤ rem then prev r' v p
          else
            let j := ϱ - (rem + 1)
            decide (subLoadNat v j p > 2 * F * S_scale * B) ||
            prev rem v (2 * p) || prev rem v (2 * p + 1) ||
            (List.finRange E).any fun e =>
              let s := stepOf e
              if 1 ≤ s ∧ s ≤ rem + 1 then
                let τs := θVal (bitsToNat (shift e)) >>> (ϱ - (j + s))
                (List.range (2 ^ s)).any fun q =>
                  let p' := ((p <<< s) ^^^ q) ^^^ τs
                  (decide (src e = v) && prev (rem + 1 - s) (dst e) p') ||
                  (decide (dst e = v) && prev (rem + 1 - s) (src e) p')
              else false)
    (∀ rem r' v p, r' ≤ rem → tbl rem r' v p = tbl r' r' v p) ∧
    (∀ r' v p, r' ≤ ϱ → tbl ϱ r' v p = false →
      subLoadNat v (ϱ - r') p ≤ 2 * F * S_scale * B) ∧
    (∀ rem v p, rem + 1 ≤ ϱ → tbl ϱ (rem + 1) v p = false →
      ∀ (e : Fin E), 1 ≤ stepOf e → stepOf e ≤ rem + 1 →
        let j := ϱ - (rem + 1)
        let s := stepOf e
        let τs := θVal (bitsToNat (shift e)) >>> (ϱ - (j + s))
        ∀ q < 2 ^ s,
          let p' := ((p <<< s) ^^^ q) ^^^ τs
          (src e = v → tbl ϱ (rem + 1 - s) (dst e) p' = false) ∧
          (dst e = v → tbl ϱ (rem + 1 - s) (src e) p' = false)) := by
  intro subLoadNat tbl
  have hstab : ∀ rem r' v p, r' ≤ rem → tbl rem r' v p = tbl r' r' v p := by
    intro rem
    induction rem with
    | zero => intro r' v p h; obtain rfl : r' = 0 := Nat.eq_zero_of_le_zero h; rfl
    | succ rem ih =>
      intro r' v p hle
      by_cases heq : r' = rem + 1
      · subst heq; rfl
      · have hlt : r' ≤ rem := by omega
        show (if r' ≤ rem then tbl rem r' v p else _) = tbl r' r' v p
        rw [if_pos hlt]; exact ih r' v p hlt
  have hload : ∀ r' v p, r' ≤ ϱ → tbl ϱ r' v p = false →
      subLoadNat v (ϱ - r') p ≤ 2 * F * S_scale * B := by
    intro r' v p hr hfalse
    rw [hstab ϱ r' v p hr] at hfalse
    cases r' with
    | zero =>
      simp only [Nat.sub_zero]
      have : decide (subLoadNat v ϱ p > 2 * F * S_scale * B) = false := hfalse
      simp only [decide_eq_false_iff_not, gt_iff_lt, not_lt] at this; exact this
    | succ rem =>
      have hstep : tbl (rem + 1) (rem + 1) v p = false := hfalse
      change (if rem + 1 ≤ rem then _ else _) = false at hstep
      rw [if_neg (by omega)] at hstep
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt, not_lt] at hstep
      exact hstep.1.1.1
  have hprop : ∀ rem v p, rem + 1 ≤ ϱ → tbl ϱ (rem + 1) v p = false →
      ∀ (e : Fin E), 1 ≤ stepOf e → stepOf e ≤ rem + 1 →
        let j := ϱ - (rem + 1)
        let s := stepOf e
        let τs := θVal (bitsToNat (shift e)) >>> (ϱ - (j + s))
        ∀ q < 2 ^ s,
          let p' := ((p <<< s) ^^^ q) ^^^ τs
          (src e = v → tbl ϱ (rem + 1 - s) (dst e) p' = false) ∧
          (dst e = v → tbl ϱ (rem + 1 - s) (src e) p' = false) := by
    intro rem v p hr hfalse e hs1 hsr j s τs q hq p'
    rw [hstab ϱ (rem + 1) v p hr] at hfalse
    change (if rem + 1 ≤ rem then _ else _) = false at hfalse
    rw [if_neg (by omega)] at hfalse
    simp only [Bool.or_eq_false_iff] at hfalse
    have hany := hfalse.2
    rw [List.any_eq_false] at hany
    have he := hany e (List.mem_finRange e)
    rw [if_pos ⟨hs1, hsr⟩, Bool.not_eq_true, List.any_eq_false] at he
    have hq_res := he q (List.mem_range.mpr hq)
    rw [Bool.not_eq_true] at hq_res
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hq_res
    change (¬src e = v ∨ tbl rem (rem + 1 - s) (dst e) p' = false) ∧
           (¬dst e = v ∨ tbl rem (rem + 1 - s) (src e) p' = false) at hq_res
    rw [hstab ϱ (rem + 1 - s) (dst e) p' (by omega),
        hstab ϱ (rem + 1 - s) (src e) p' (by omega)]
    rw [hstab rem (rem + 1 - s) (dst e) p' (by omega),
        hstab rem (rem + 1 - s) (src e) p' (by omega)] at hq_res
    constructor
    · intro hsrc
      rcases hq_res.1 with h | h
      · exact absurd hsrc h
      · exact h
    · intro hdst
      rcases hq_res.2 with h | h
      · exact absurd hdst h
      · exact h
  exact ⟨hstab, hload, hprop⟩

private lemma jUnm_props {H E μ ϱ F S_scale B : ℕ}
    (hF : 1 ≤ F) (_hϱμ : ϱ ≤ μ)
    (src dst : Fin E → Fin H) (shift : Fin E → (Fin μ → Bool)) (stepOf : Fin E → ℕ)
    (hstep_pos : ∀ e, 1 ≤ stepOf e)
    (θVal : ℕ → ℕ)
    (_hθ_lt : ∀ x : Fin (2 ^ μ), θVal x.1 < 2 ^ μ)
    (hθ_xor : ∀ x y : Fin (2 ^ μ), θVal (x.1 ^^^ y.1) = θVal x.1 ^^^ θVal y.1)
    (hθ_inj : Function.Injective fun x : Fin (2 ^ μ) => θVal x.1)
    (loadNat : Fin H → (Fin μ → Bool) → ℕ)
    (hload_le : ∀ v x, loadNat v x ≤ S_scale * B)
    (eV : Fin H → ℕ)
    (heV_le : ∀ v, eV v ≤ ϱ)
    (heV_smooth : ∀ e, eV (src e) ≤ eV (dst e) + stepOf e / 2 ∧
                       eV (dst e) ≤ eV (src e) + stepOf e / 2) :
    let jV (v : Fin H) : ℕ := ϱ - eV v
    let subLoadNat (v : Fin H) (j p : ℕ) : ℕ :=
      ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal x.1 >>> (ϱ - j) = p),
        loadNat v (natToBits x.1)
    let tbl : ℕ → ℕ → Fin H → ℕ → Bool :=
      Nat.rec
        (fun _ v p => decide (subLoadNat v ϱ p > 2 * F * S_scale * B))
        (fun rem prev r' v p =>
          if r' ≤ rem then prev r' v p
          else
            let j := ϱ - (rem + 1)
            decide (subLoadNat v j p > 2 * F * S_scale * B) ||
            prev rem v (2 * p) || prev rem v (2 * p + 1) ||
            (List.finRange E).any fun e =>
              let s := stepOf e
              if 1 ≤ s ∧ s ≤ rem + 1 then
                let τs := θVal (bitsToNat (shift e)) >>> (ϱ - (j + s))
                (List.range (2 ^ s)).any fun q =>
                  let p' := ((p <<< s) ^^^ q) ^^^ τs
                  (decide (src e = v) && prev (rem + 1 - s) (dst e) p') ||
                  (decide (dst e = v) && prev (rem + 1 - s) (src e) p')
              else false)
    let baseMarkNat (v : Fin H) (j p : ℕ) : Bool := tbl ϱ (ϱ - j) v p
    let jUnm (v : Fin H) (x : Fin μ → Bool) : ℕ :=
      ((List.range (ϱ + 1)).find? fun j =>
        decide (jV v ≤ j) && !baseMarkNat v j (θVal (bitsToNat x) >>> (ϱ - j))).getD ϱ
    (∀ v x, jV v ≤ jUnm v x ∧ jUnm v x ≤ ϱ ∧
      baseMarkNat v (jUnm v x) (θVal (bitsToNat x) >>> (ϱ - jUnm v x)) = false ∧
      subLoadNat v (jUnm v x) (θVal (bitsToNat x) >>> (ϱ - jUnm v x)) ≤ 2 * F * S_scale * B ∧
      ∀ j', jV v ≤ j' → j' < jUnm v x →
        baseMarkNat v j' (θVal (bitsToNat x) >>> (ϱ - j')) = true) ∧
    (∀ v x, baseMarkNat v (jV v) (θVal (bitsToNat x) >>> eV v) = false → jUnm v x = jV v) ∧
    (∀ e x,
      let j₁ := jUnm (src e) x
      let j₂ := jUnm (dst e) (xorVec x (shift e))
      let p₁ := (θVal (bitsToNat x) >>> (ϱ - j₁)) % 2 ^ j₁
      let p₂ := (θVal (bitsToNat (xorVec x (shift e))) >>> (ϱ - j₂)) % 2 ^ j₂
      let τ_lo := θVal (bitsToNat (shift e)) % 2 ^ ϱ
      j₁ ≤ j₂ + stepOf e ∧ j₂ ≤ j₁ + stepOf e ∧
      relCodeOf ϱ (stepOf e) j₁ j₂ p₂ τ_lo < K_rc (stepOf e) ∧
      applyRelCode ϱ (stepOf e) j₁ p₁ τ_lo (relCodeOf ϱ (stepOf e) j₁ j₂ p₂ τ_lo) = some (j₂, p₂) ∧
      relCodeOf ϱ (stepOf e) j₂ j₁ p₁ τ_lo < K_rc (stepOf e) ∧
      applyRelCode ϱ (stepOf e) j₂ p₂ τ_lo (relCodeOf ϱ (stepOf e) j₂ j₁ p₁ τ_lo) = some (j₁, p₁)) := by
  intro jV subLoadNat tbl baseMarkNat jUnm
  have ⟨hstab, hload, hprop⟩ := baseMarkTableNat_self (ϱ := ϱ) (F := F) (S_scale := S_scale) (B := B)
    src dst shift stepOf θVal loadNat
  have hleaf_unm : ∀ v p, baseMarkNat v ϱ p = false := by
    intro v p
    change tbl ϱ (ϱ - ϱ) v p = false
    rw [Nat.sub_self]
    have h0 := hstab ϱ 0 v p (Nat.zero_le ϱ)
    change tbl ϱ 0 v p = tbl 0 0 v p at h0
    rw [h0]
    change decide (subLoadNat v ϱ p > 2 * F * S_scale * B) = false
    rw [decide_eq_false_iff_not, gt_iff_lt, not_lt]
    dsimp only [subLoadNat]; rw [Nat.sub_self]
    have hcard : (Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal x.1 >>> 0 = p)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.shiftRight_zero] at ha hb
      exact hθ_inj (ha.trans hb.symm)
    calc (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal x.1 >>> 0 = p),
            loadNat v (natToBits x.1))
        ≤ ∑ _ ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal x.1 >>> 0 = p),
            (S_scale * B) := Finset.sum_le_sum fun x _ => hload_le v _
      _ = (Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal x.1 >>> 0 = p)).card * (S_scale * B) := by
            simp
      _ ≤ 1 * (S_scale * B) := Nat.mul_le_mul_right _ hcard
      _ ≤ 2 * F * S_scale * B := by
            calc 1 * (S_scale * B) ≤ (2 * F) * (S_scale * B) := Nat.mul_le_mul_right _ (by omega)
              _ = 2 * F * S_scale * B := by ring
  have hjUnm_basic : ∀ v x, jV v ≤ jUnm v x ∧ jUnm v x ≤ ϱ ∧
      baseMarkNat v (jUnm v x) (θVal (bitsToNat x) >>> (ϱ - jUnm v x)) = false ∧
      subLoadNat v (jUnm v x) (θVal (bitsToNat x) >>> (ϱ - jUnm v x)) ≤ 2 * F * S_scale * B ∧
      ∀ j', jV v ≤ j' → j' < jUnm v x →
        baseMarkNat v j' (θVal (bitsToNat x) >>> (ϱ - j')) = true := by
    intro v x
    set P : ℕ → Bool := fun j =>
      decide (jV v ≤ j) && !baseMarkNat v j (θVal (bitsToNat x) >>> (ϱ - j))
    have hPϱ : P ϱ = true := by
      simp only [P, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      exact ⟨Nat.sub_le ϱ (eV v), hleaf_unm v _⟩
    have hex : ∃ j ∈ List.range (ϱ + 1), P j = true :=
      ⟨ϱ, List.mem_range.mpr (Nat.lt_succ_self ϱ), hPϱ⟩
    rcases List.find?_isSome.mpr hex |> Option.isSome_iff_exists.mp with ⟨j, hj⟩
    have hj_eq : jUnm v x = j := by dsimp only [jUnm]; change ((List.range (ϱ + 1)).find? P).getD ϱ = j; rw [hj]; rfl
    have hmem : j ∈ List.range (ϱ + 1) := List.mem_of_find?_eq_some hj
    have hj_le : j ≤ ϱ := Nat.lt_succ_iff.mp (List.mem_range.mp hmem)
    have hPj : P j = true := List.find?_some hj
    simp only [P, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hPj
    have hld := hload (ϱ - j) v (θVal (bitsToNat x) >>> (ϱ - j)) (Nat.sub_le ϱ j) hPj.2
    rw [Nat.sub_sub_self hj_le] at hld
    refine ⟨hj_eq ▸ hPj.1, hj_eq ▸ hj_le, hj_eq ▸ hPj.2, hj_eq ▸ hld, ?_⟩
    intro j' hj'1 hj'2
    rw [hj_eq] at hj'2
    have hlt_range : j' < ϱ + 1 := by omega
    have hne : P j' = false := by
      by_contra htrue
      have htrue' : P j' = true := Bool.eq_true_of_not_eq_false htrue
      have hmin := List.find?_eq_some_iff_append.mp hj
      rcases hmin with ⟨_, xs, ys, happ, hall⟩
      have hlen : (List.range (ϱ + 1))[j']'(by rw [List.length_range]; exact hlt_range) = j' :=
        List.getElem_range _
      have hlen_xs : xs.length = j := by
        have hget : (List.range (ϱ + 1))[xs.length]'(by rw [happ]; simp) = j := by
          simp [happ]
        rw [List.getElem_range] at hget; exact hget
      have hj'_in_xs : j' ∈ xs := by
        have h1 : (xs ++ j :: ys)[j']'(by rw [← happ, List.length_range]; exact hlt_range) = j' := by
          have hget : (xs ++ j :: ys)[j']'(by rw [← happ, List.length_range]; exact hlt_range) =
              (List.range (ϱ + 1))[j']'(by rw [List.length_range]; exact hlt_range) := by
            congr 1; exact happ.symm
          exact hget.trans (List.getElem_range _)
        rw [List.getElem_append_left (by omega)] at h1
        exact h1 ▸ List.getElem_mem _
      have := hall j' hj'_in_xs
      rw [htrue'] at this; exact absurd this (by decide)
    simp only [P, Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false'] at hne
    rcases hne with h | h
    · exact absurd hj'1 h
    · exact h
  have hgood_eq : ∀ v x, baseMarkNat v (jV v) (θVal (bitsToNat x) >>> eV v) = false → jUnm v x = jV v := by
    intro v x hbm
    have ⟨hge, _, _, _, hmin⟩ := hjUnm_basic v x
    by_contra hne
    have hlt : jV v < jUnm v x := by omega
    have htrue := hmin (jV v) le_rfl hlt
    have hsub : ϱ - jV v = eV v := by dsimp only [jV]; have := heV_le v; omega
    rw [hsub, hbm] at htrue; exact Bool.false_ne_true htrue
  have hsmooth_one : ∀ (e : Fin E) (x : Fin μ → Bool) (isDst : Bool),
      let u := if isDst then dst e else src e
      let w := if isDst then src e else dst e
      let xu := if isDst then xorVec x (shift e) else x
      let xw := if isDst then x else xorVec x (shift e)
      jUnm w xw ≤ jUnm u xu + stepOf e := by
    intro e x isDst u w xu xw
    by_contra hgt
    push Not at hgt
    set j₁ := jUnm u xu
    set j₂ := jUnm w xw
    set s := stepOf e
    have hs1 : 1 ≤ s := hstep_pos e
    have ⟨hj₁_ge, hj₁_le, hbm₁, _, _⟩ := hjUnm_basic u xu
    have ⟨hj₂_ge, hj₂_le, _, _, hmin₂⟩ := hjUnm_basic w xw
    have hj'_le : j₁ + s ≤ ϱ := by omega
    have heVs := heV_smooth e
    have hjV_diff : jV w ≤ jV u + s := by
      dsimp only [jV, u, w]
      have h1 := heV_le (src e); have h2 := heV_le (dst e)
      cases isDst <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    have hj'_ge : jV w ≤ j₁ + s := by omega
    have hbm₂_true : baseMarkNat w (j₁ + s) (θVal (bitsToNat xw) >>> (ϱ - (j₁ + s))) = true :=
      hmin₂ (j₁ + s) hj'_ge (by omega)
    set rem := ϱ - j₁ - 1
    have hrem : rem + 1 = ϱ - j₁ := by omega
    have hrem_le : rem + 1 ≤ ϱ := by omega
    have hsr : s ≤ rem + 1 := by omega
    have hj_eq : ϱ - (rem + 1) = j₁ := by omega
    have hsub_eq : rem + 1 - s = ϱ - (j₁ + s) := by omega
    have hbm₁' : tbl ϱ (rem + 1) u (θVal (bitsToNat xu) >>> (ϱ - j₁)) = false := by
      rw [hrem]; exact hbm₁
    have hxor_uw : θVal (bitsToNat xw) = θVal (bitsToNat xu) ^^^ θVal (bitsToNat (shift e)) := by
      have hx : bitsToNat xw = bitsToNat xu ^^^ bitsToNat (shift e) := by
        dsimp only [xu, xw]
        cases isDst <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact bitsToNat_xorVec x (shift e)
        · rw [bitsToNat_xorVec, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have h1 := hθ_xor ⟨bitsToNat xu, bitsToNat_lt _⟩ ⟨bitsToNat (shift e), bitsToNat_lt _⟩
      dsimp only at h1; rw [hx, h1]
    set p₁ := θVal (bitsToNat xu) >>> (ϱ - j₁)
    set q := (θVal (bitsToNat xu) >>> (ϱ - (j₁ + s))) % 2 ^ s
    have hq_lt : q < 2 ^ s := Nat.mod_lt _ (Nat.two_pow_pos s)
    have hp'_eq : ((p₁ <<< s) ^^^ q) ^^^ (θVal (bitsToNat (shift e)) >>> (ϱ - (j₁ + s))) =
        θVal (bitsToNat xw) >>> (ϱ - (j₁ + s)) := by
      rw [hxor_uw, shiftRight_xor_eq]; congr 1
      apply Nat.eq_of_testBit_eq; intro k
      simp only [p₁, q, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight]
      by_cases hks : k < s
      · have hns : ¬(s ≤ k) := by omega
        simp [hks, hns]
      · have hsk : s ≤ k := by omega
        have hidx : ϱ - j₁ + (k - s) = ϱ - (j₁ + s) + k := by omega
        simp [hks, hsk, hidx]
    have hstep_prop := hprop rem u p₁ hrem_le hbm₁' e hs1 hsr q hq_lt
    dsimp only at hstep_prop
    rw [hj_eq, hsub_eq, hp'_eq] at hstep_prop
    have hbm₂_false : baseMarkNat w (j₁ + s) (θVal (bitsToNat xw) >>> (ϱ - (j₁ + s))) = false := by
      dsimp only [baseMarkNat]
      cases isDst
      · exact hstep_prop.1 rfl
      · exact hstep_prop.2 rfl
    rw [hbm₂_true] at hbm₂_false; exact absurd hbm₂_false (by decide)
  refine ⟨hjUnm_basic, hgood_eq, ?_⟩
  intro e x
  have h1 := hsmooth_one e x true
  have h2 := hsmooth_one e x false
  dsimp only at h1 h2
  have hxor_e : θVal (bitsToNat (xorVec x (shift e))) % 2 ^ ϱ =
      (θVal (bitsToNat x) ^^^ θVal (bitsToNat (shift e))) % 2 ^ ϱ := by
    have h := hθ_xor ⟨bitsToNat x, bitsToNat_lt _⟩ ⟨bitsToNat (shift e), bitsToNat_lt _⟩
    dsimp only at h; rw [bitsToNat_xorVec, h]
  have hxor_e_sym : θVal (bitsToNat x) % 2 ^ ϱ =
      (θVal (bitsToNat (xorVec x (shift e))) ^^^ θVal (bitsToNat (shift e))) % 2 ^ ϱ := by
    rw [mod_two_pow_xor_eq, hxor_e, ← mod_two_pow_xor_eq, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hr1 := applyRelCode_relCodeOf (hjUnm_basic (src e) x).2.1
    (hjUnm_basic (dst e) (xorVec x (shift e))).2.1 h1 h2 hxor_e
  have hr2 := applyRelCode_relCodeOf (hjUnm_basic (dst e) (xorVec x (shift e))).2.1
    (hjUnm_basic (src e) x).2.1 h2 h1 hxor_e_sym
  exact ⟨h1, h2, hr1.1, hr1.2, hr2.1, hr2.2⟩

/-! ## Section 5: Prefix-Sum Dealing, Contact Intervals, `unitRank`, and BvN Packing -/

private lemma prefix_bin_sum_le {α : Type*} [DecidableEq α]
    (S : Finset α) (key : α → ℕ) (hkey_inj : ∀ x ∈ S, ∀ y ∈ S, key x = key y → x = y)
    (w : α → ℕ) (W step Y : ℕ) (hstep_pos : 1 ≤ step) (hY : 1 ≤ Y)
    (hw_le : ∀ x ∈ S, w x ≤ W) (htot : ∑ x ∈ S, w x ≤ Y * step) (a : Fin Y) :
    let pref (x : α) : ℕ := ∑ y ∈ S.filter (fun y => key y < key x), w y
    let bin (x : α) : Fin Y :=
      ⟨min (Y - 1) (pref x / step), Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)⟩
    (∑ x ∈ S.filter (fun x => bin x = a), w x) ≤ step + W := by
  intro pref bin
  set T := S.filter (fun x => bin x = a)
  by_cases hne : T.Nonempty
  · have hTsub : T ⊆ S := Finset.filter_subset _ S
    obtain ⟨xMin, hxMin_mem, hxMin_le⟩ := T.exists_min_image key hne
    obtain ⟨xMax, hxMax_mem, hxMax_ge⟩ := T.exists_max_image key hne
    have hT_sub_diff : T.erase xMax ⊆
        (S.filter (fun y => key y < key xMax)) \ (S.filter (fun y => key y < key xMin)) := by
      intro y hy
      have hy_ne : y ≠ xMax := (Finset.mem_erase.mp hy).1
      have hyT : y ∈ T := (Finset.mem_erase.mp hy).2
      have hyS : y ∈ S := hTsub hyT
      have hky_le : key y ≤ key xMax := hxMax_ge y hyT
      have hky_ne : key y ≠ key xMax := fun h => hy_ne (hkey_inj y hyS xMax (hTsub hxMax_mem) h)
      have hky_ge : key xMin ≤ key y := hxMin_le y hyT
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨hyS, by omega⟩, fun h => by omega⟩
    have hsub_pref : S.filter (fun y => key y < key xMin) ⊆ S.filter (fun y => key y < key xMax) := by
      intro y hy
      rw [Finset.mem_filter] at hy ⊢
      have := hxMax_ge xMin hxMin_mem
      exact ⟨hy.1, by omega⟩
    have hsum_T : ∑ x ∈ T, w x ≤ (pref xMax - pref xMin) + w xMax := by
      rw [← Finset.add_sum_erase T w hxMax_mem, add_comm]
      have h1 : ∑ x ∈ T.erase xMax, w x ≤
          ∑ x ∈ (S.filter (fun y => key y < key xMax)) \ (S.filter (fun y => key y < key xMin)), w x :=
        Finset.sum_le_sum_of_subset hT_sub_diff
      have h2 : (∑ x ∈ (S.filter (fun y => key y < key xMax)) \ (S.filter (fun y => key y < key xMin)), w x) +
          pref xMin = pref xMax := Finset.sum_sdiff hsub_pref
      omega
    have hbinMin : bin xMin = a := (Finset.mem_filter.mp hxMin_mem).2
    have hbinMax : bin xMax = a := (Finset.mem_filter.mp hxMax_mem).2
    have hmin_ge : a.1 * step ≤ pref xMin := by
      have h1 : a.1 ≤ pref xMin / step := by
        have := congrArg Fin.val hbinMin
        dsimp only [bin] at this
        have := Nat.min_le_right (Y - 1) (pref xMin / step)
        omega
      calc a.1 * step ≤ (pref xMin / step) * step := Nat.mul_le_mul_right step h1
        _ ≤ pref xMin := Nat.div_mul_le_self _ _
    by_cases ha_last : a.1 < Y - 1
    · have hmax_lt : pref xMax < (a.1 + 1) * step := by
        have h1 : pref xMax / step = a.1 := by
          have := congrArg Fin.val hbinMax
          dsimp only [bin] at this
          omega
        have := Nat.lt_mul_div_succ (pref xMax) (by omega : 0 < step)
        rw [h1] at this; nlinarith
      have hwMax := hw_le xMax (hTsub hxMax_mem)
      have hmul_eq : (a.1 + 1) * step = a.1 * step + step := by ring
      omega
    · have ha_eq : a.1 = Y - 1 := by omega
      have htot_sub : pref xMax + w xMax ≤ ∑ x ∈ S, w x := by
        have hxMaxS : xMax ∈ S := hTsub hxMax_mem
        have hdisj : xMax ∉ S.filter (fun y => key y < key xMax) := by
          simp
        have hsub : insert xMax (S.filter (fun y => key y < key xMax)) ⊆ S := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact hxMaxS
          · exact (Finset.mem_filter.mp hy').1
        calc pref xMax + w xMax
            = ∑ x ∈ insert xMax (S.filter (fun y => key y < key xMax)), w x := by
                rw [Finset.sum_insert hdisj, add_comm]
          _ ≤ ∑ x ∈ S, w x := Finset.sum_le_sum_of_subset hsub
      have : (Y - 1) * step + step = Y * step := by
        have : Y - 1 + 1 = Y := by omega
        calc (Y - 1) * step + step = (Y - 1 + 1) * step := by ring
          _ = Y * step := by rw [this]
      rw [ha_eq] at hmin_ge
      have hple : pref xMin ≤ pref xMax := Finset.sum_le_sum_of_subset hsub_pref
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact Nat.zero_le _

private lemma unitRank_inj_and_lt {H E μ u : ℕ} (_hu : 1 ≤ u)
    (eV : Fin H → ℕ) (src dst : Fin E → Fin H)
    (width : Fin E → (Fin μ → Bool) → ℕ)
    (θVal : ℕ → ℕ) (hθ_inj : Function.Injective fun x : Fin (2 ^ μ) => θVal x.1)
    (e : Fin E) :
    let eMin := min (eV (src e)) (eV (dst e))
    let unitRank (xSrc : Fin μ → Bool) (chunk : ℕ) : ℕ :=
      let bSrc := θVal (bitsToNat xSrc)
      let c := bSrc >>> eMin
      let off := bSrc % 2 ^ eMin
      (∑ x' ∈ Finset.univ.filter (fun x' : Fin (2 ^ μ) =>
          θVal x'.1 >>> eMin = c ∧ θVal x'.1 % 2 ^ eMin < off),
        (width e (natToBits x'.1) / u)) + chunk
    (∀ (x₁ x₂ : Fin μ → Bool) ch₁ ch₂,
      θVal (bitsToNat x₁) >>> eMin = θVal (bitsToNat x₂) >>> eMin →
      ch₁ < width e x₁ / u → ch₂ < width e x₂ / u →
      unitRank x₁ ch₁ = unitRank x₂ ch₂ → x₁ = x₂ ∧ ch₁ = ch₂) ∧
    (∀ (xSrc : Fin μ → Bool) ch, ch < width e xSrc / u →
      unitRank xSrc ch <
        ∑ x' ∈ Finset.univ.filter (fun x' : Fin (2 ^ μ) =>
            θVal x'.1 >>> eMin = θVal (bitsToNat xSrc) >>> eMin),
          (width e (natToBits x'.1) / u)) := by
  intro eMin unitRank
  have hkey_inj : ∀ (x₁ x₂ : Fin μ → Bool),
      θVal (bitsToNat x₁) >>> eMin = θVal (bitsToNat x₂) >>> eMin →
      θVal (bitsToNat x₁) % 2 ^ eMin = θVal (bitsToNat x₂) % 2 ^ eMin → x₁ = x₂ := by
    intro x₁ x₂ hhi hlo
    have heq : θVal (bitsToNat x₁) = θVal (bitsToNat x₂) := by
      have h1 := Nat.div_add_mod (θVal (bitsToNat x₁)) (2 ^ eMin)
      have h2 := Nat.div_add_mod (θVal (bitsToNat x₂)) (2 ^ eMin)
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at hhi
      rw [hhi] at h1; omega
    have hf : (⟨bitsToNat x₁, bitsToNat_lt x₁⟩ : Fin (2 ^ μ)) = ⟨bitsToNat x₂, bitsToNat_lt x₂⟩ :=
      hθ_inj heq
    have hbn : bitsToNat x₁ = bitsToNat x₂ := congrArg Fin.val hf
    rw [← natToBits_bitsToNat x₁, ← natToBits_bitsToNat x₂, hbn]
  have hlt_ord : ∀ (x₁ x₂ : Fin μ → Bool) ch₁ ch₂,
      θVal (bitsToNat x₁) >>> eMin = θVal (bitsToNat x₂) >>> eMin →
      θVal (bitsToNat x₁) % 2 ^ eMin < θVal (bitsToNat x₂) % 2 ^ eMin →
      ch₁ < width e x₁ / u → unitRank x₁ ch₁ < unitRank x₂ ch₂ := by
    intro x₁ x₂ ch₁ ch₂ hhi hlt hch₁
    set c := θVal (bitsToNat x₁) >>> eMin
    set S₁ := Finset.univ.filter (fun x' : Fin (2 ^ μ) =>
      θVal x'.1 >>> eMin = c ∧ θVal x'.1 % 2 ^ eMin < θVal (bitsToNat x₁) % 2 ^ eMin)
    set S₂ := Finset.univ.filter (fun x' : Fin (2 ^ μ) =>
      θVal x'.1 >>> eMin = c ∧ θVal x'.1 % 2 ^ eMin < θVal (bitsToNat x₂) % 2 ^ eMin)
    let x₁F : Fin (2 ^ μ) := ⟨bitsToNat x₁, bitsToNat_lt x₁⟩
    have hx₁_not : x₁F ∉ S₁ := by simp [S₁, x₁F]
    have hsub : insert x₁F S₁ ⊆ S₂ := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · simp [S₂, x₁F, c, hlt]
      · simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hy' ⊢
        exact ⟨hy'.1, lt_trans hy'.2 hlt⟩
    have hsum_le : (∑ x' ∈ S₁, width e (natToBits x'.1) / u) + width e x₁ / u ≤
        ∑ x' ∈ S₂, width e (natToBits x'.1) / u := by
      calc (∑ x' ∈ S₁, width e (natToBits x'.1) / u) + width e x₁ / u
          = ∑ x' ∈ insert x₁F S₁, width e (natToBits x'.1) / u := by
              rw [Finset.sum_insert hx₁_not, add_comm]; congr 1
              simp [x₁F, natToBits_bitsToNat]
        _ ≤ ∑ x' ∈ S₂, width e (natToBits x'.1) / u := Finset.sum_le_sum_of_subset hsub
    dsimp only [unitRank]
    rw [← hhi]
    change (∑ x' ∈ S₁, width e (natToBits x'.1) / u) + ch₁ <
      (∑ x' ∈ S₂, width e (natToBits x'.1) / u) + ch₂
    omega
  constructor
  · intro x₁ x₂ ch₁ ch₂ hhi hch₁ hch₂ hrk
    rcases lt_trichotomy (θVal (bitsToNat x₁) % 2 ^ eMin) (θVal (bitsToNat x₂) % 2 ^ eMin) with hlt | heq | hgt
    · exact absurd hrk (ne_of_lt (hlt_ord x₁ x₂ ch₁ ch₂ hhi hlt hch₁))
    · have hx : x₁ = x₂ := hkey_inj x₁ x₂ hhi heq
      subst hx
      dsimp only [unitRank] at hrk
      exact ⟨rfl, by omega⟩
    · exact absurd hrk.symm (ne_of_lt (hlt_ord x₂ x₁ ch₂ ch₁ hhi.symm hgt hch₂))
  · intro xSrc ch hch
    set c := θVal (bitsToNat xSrc) >>> eMin
    set S₁ := Finset.univ.filter (fun x' : Fin (2 ^ μ) =>
      θVal x'.1 >>> eMin = c ∧ θVal x'.1 % 2 ^ eMin < θVal (bitsToNat xSrc) % 2 ^ eMin)
    set S_all := Finset.univ.filter (fun x' : Fin (2 ^ μ) => θVal x'.1 >>> eMin = c)
    let xF : Fin (2 ^ μ) := ⟨bitsToNat xSrc, bitsToNat_lt xSrc⟩
    have hx_not : xF ∉ S₁ := by simp [S₁, xF]
    have hsub : insert xF S₁ ⊆ S_all := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · simp [S_all, xF, c]
      · simp only [S₁, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hy' ⊢
        exact hy'.1
    have hsum_le : (∑ x' ∈ S₁, width e (natToBits x'.1) / u) + width e xSrc / u ≤
        ∑ x' ∈ S_all, width e (natToBits x'.1) / u := by
      calc (∑ x' ∈ S₁, width e (natToBits x'.1) / u) + width e xSrc / u
          = ∑ x' ∈ insert xF S₁, width e (natToBits x'.1) / u := by
              rw [Finset.sum_insert hx_not, add_comm]; congr 1
              simp [xF, natToBits_bitsToNat]
        _ ≤ ∑ x' ∈ S_all, width e (natToBits x'.1) / u := Finset.sum_le_sum_of_subset hsub
    dsimp only [unitRank]
    change (∑ x' ∈ S₁, width e (natToBits x'.1) / u) + ch <
      ∑ x' ∈ S_all, width e (natToBits x'.1) / u
    omega

/-! ## Section 6: Contact Intervals & Full Assembly Lemma -/

private lemma contact_intervals_props {H E Δ : ℕ}
    (eV : Fin H → ℕ) (src dst : Fin E → Fin H)
    (actInc : Fin H → Fin Δ → Option (Fin E × Bool))
    (qOfEdge : Fin E → ℕ) :
    let eMinEdge (e : Fin E) : ℕ := min (eV (src e)) (eV (dst e))
    let contactOff (v : Fin H) (aIdx : Fin Δ) (subC : ℕ) : ℕ :=
      (∑ a' ∈ Finset.univ.filter (fun a' : Fin Δ => a'.1 < aIdx.1),
        Option.elim (actInc v a') 0 fun pr =>
          2 ^ (eV v - eMinEdge pr.1) * qOfEdge pr.1) +
      Option.elim (actInc v aIdx) 0 fun pr => subC * qOfEdge pr.1
    (∀ v aIdx pr s t,
      actInc v aIdx = some pr → s < 2 ^ (eV v - eMinEdge pr.1) → t < qOfEdge pr.1 →
      contactOff v aIdx s + t <
        ∑ a' : Fin Δ, Option.elim (actInc v a') 0 fun pr' =>
          2 ^ (eV v - eMinEdge pr'.1) * qOfEdge pr'.1) ∧
    (∀ v a₁ a₂ pr₁ pr₂ s₁ s₂,
      actInc v a₁ = some pr₁ → actInc v a₂ = some pr₂ →
      s₁ < 2 ^ (eV v - eMinEdge pr₁.1) → s₂ < 2 ^ (eV v - eMinEdge pr₂.1) →
      (a₁ ≠ a₂ ∨ s₁ ≠ s₂) →
      ∀ t₁ t₂, t₁ < qOfEdge pr₁.1 → t₂ < qOfEdge pr₂.1 →
        contactOff v a₁ s₁ + t₁ ≠ contactOff v a₂ s₂ + t₂) := by
  intro eMinEdge contactOff
  let f (v : Fin H) (a' : Fin Δ) : ℕ :=
    Option.elim (actInc v a') 0 fun pr' => 2 ^ (eV v - eMinEdge pr'.1) * qOfEdge pr'.1
  have hlt_a : ∀ v (a₁ a₂ : Fin Δ) pr₁ s₁ t₁,
      a₁.1 < a₂.1 → actInc v a₁ = some pr₁ →
      s₁ < 2 ^ (eV v - eMinEdge pr₁.1) → t₁ < qOfEdge pr₁.1 →
      contactOff v a₁ s₁ + t₁ <
        ∑ a' ∈ Finset.univ.filter (fun a' : Fin Δ => a'.1 < a₂.1), f v a' := by
    intro v a₁ a₂ pr₁ s₁ t₁ hlt ha₁ hs₁ ht₁
    have hstep : s₁ * qOfEdge pr₁.1 + t₁ < f v a₁ := by
      dsimp only [f]; rw [ha₁]; dsimp only [Option.elim]
      have hle : s₁ + 1 ≤ 2 ^ (eV v - eMinEdge pr₁.1) := hs₁
      calc s₁ * qOfEdge pr₁.1 + t₁
          < (s₁ + 1) * qOfEdge pr₁.1 := by rw [add_mul, one_mul]; omega
        _ ≤ 2 ^ (eV v - eMinEdge pr₁.1) * qOfEdge pr₁.1 := Nat.mul_le_mul_right _ hle
    have hnot : a₁ ∉ Finset.univ.filter (fun a' : Fin Δ => a'.1 < a₁.1) := by simp
    have hsub : insert a₁ (Finset.univ.filter (fun a' : Fin Δ => a'.1 < a₁.1)) ⊆
        Finset.univ.filter (fun a' : Fin Δ => a'.1 < a₂.1) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx' ⊢; omega
    dsimp only [contactOff]; rw [ha₁]; dsimp only [Option.elim]
    calc (∑ a' ∈ Finset.univ.filter (fun a' : Fin Δ => a'.1 < a₁.1), f v a') +
            s₁ * qOfEdge pr₁.1 + t₁
        < (∑ a' ∈ Finset.univ.filter (fun a' : Fin Δ => a'.1 < a₁.1), f v a') + f v a₁ := by omega
      _ = ∑ a' ∈ insert a₁ (Finset.univ.filter (fun a' : Fin Δ => a'.1 < a₁.1)), f v a' := by
            rw [Finset.sum_insert hnot, add_comm]
      _ ≤ ∑ a' ∈ Finset.univ.filter (fun a' : Fin Δ => a'.1 < a₂.1), f v a' :=
            Finset.sum_le_sum_of_subset hsub
  constructor
  · intro v aIdx pr s t ha hs ht
    have hstep : s * qOfEdge pr.1 + t < f v aIdx := by
      dsimp only [f]; rw [ha]; dsimp only [Option.elim]
      have hle : s + 1 ≤ 2 ^ (eV v - eMinEdge pr.1) := hs
      calc s * qOfEdge pr.1 + t
          < (s + 1) * qOfEdge pr.1 := by rw [add_mul, one_mul]; omega
        _ ≤ 2 ^ (eV v - eMinEdge pr.1) * qOfEdge pr.1 := Nat.mul_le_mul_right _ hle
    have hnot : aIdx ∉ Finset.univ.filter (fun a' : Fin Δ => a'.1 < aIdx.1) := by simp
    dsimp only [contactOff]; rw [ha]; dsimp only [Option.elim]
    calc (∑ a' ∈ Finset.univ.filter (fun a' : Fin Δ => a'.1 < aIdx.1), f v a') +
            s * qOfEdge pr.1 + t
        < (∑ a' ∈ Finset.univ.filter (fun a' : Fin Δ => a'.1 < aIdx.1), f v a') + f v aIdx := by omega
      _ = ∑ a' ∈ insert aIdx (Finset.univ.filter (fun a' : Fin Δ => a'.1 < aIdx.1)), f v a' := by
            rw [Finset.sum_insert hnot, add_comm]
      _ ≤ ∑ a' : Fin Δ, f v a' := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  · intro v a₁ a₂ pr₁ pr₂ s₁ s₂ ha₁ ha₂ hs₁ hs₂ hne t₁ t₂ ht₁ ht₂
    rcases lt_trichotomy a₁.1 a₂.1 with hlt | heq | hgt
    · have h := hlt_a v a₁ a₂ pr₁ s₁ t₁ hlt ha₁ hs₁ ht₁
      have hge : (∑ a' ∈ Finset.univ.filter (fun a' : Fin Δ => a'.1 < a₂.1), f v a') ≤
          contactOff v a₂ s₂ + t₂ := by
        dsimp only [contactOff, f]; omega
      omega
    · have haeq : a₁ = a₂ := Fin.ext heq
      subst haeq
      rw [ha₁] at ha₂; injection ha₂ with hpr; subst hpr
      have hsne : s₁ ≠ s₂ := hne.resolve_left (not_not.mpr rfl)
      dsimp only [contactOff]; rw [ha₁]; dsimp only [Option.elim]
      rcases lt_or_gt_of_ne hsne with h | h
      · have hle : s₁ + 1 ≤ s₂ := h
        have : s₁ * qOfEdge pr₁.1 + t₁ < s₂ * qOfEdge pr₁.1 := by
          calc s₁ * qOfEdge pr₁.1 + t₁
              < (s₁ + 1) * qOfEdge pr₁.1 := by rw [add_mul, one_mul]; omega
            _ ≤ s₂ * qOfEdge pr₁.1 := Nat.mul_le_mul_right _ hle
        omega
      · have hle : s₂ + 1 ≤ s₁ := h
        have : s₂ * qOfEdge pr₁.1 + t₂ < s₁ * qOfEdge pr₁.1 := by
          calc s₂ * qOfEdge pr₁.1 + t₂
              < (s₂ + 1) * qOfEdge pr₁.1 := by rw [add_mul, one_mul]; omega
            _ ≤ s₁ * qOfEdge pr₁.1 := Nat.mul_le_mul_right _ hle
        omega
    · have h := hlt_a v a₂ a₁ pr₂ s₂ t₂ hgt ha₂ hs₂ ht₂
      have hge : (∑ a' ∈ Finset.univ.filter (fun a' : Fin Δ => a'.1 < a₁.1), f v a') ≤
          contactOff v a₁ s₁ + t₁ := by
        dsimp only [contactOff, f]; omega
      omega

private lemma isBadNat_iff_real {H E μ Δ F B K_1 : ℕ}
    (hK1 : 1 ≤ K_1)
    (isFrozen : Fin H → Bool) (src dst : Fin E → Fin H)
    (shift : Fin E → (Fin μ → Bool)) (width : Fin E → (Fin μ → Bool) → ℕ)
    (actInc : Fin H → Fin Δ → Option (Fin E × Bool))
    (eV : Fin H → ℕ) (heV_le : ∀ v, eV v ≤ μ)
    (θVal : ℕ → ℕ) (hθ_lt : ∀ x : Fin (2 ^ μ), θVal x.1 < 2 ^ μ)
    (hnoFF : ∀ e : Fin E, ¬(isFrozen (src e) = true ∧ isFrozen (dst e) = true))
    (hactInc_iff : ∀ v : Fin H, isFrozen v = false →
      ∀ (e : Fin E) (isDst : Bool),
        ((!isFrozen (src e) && !isFrozen (dst e)) = true ∧ (if isDst then dst e = v else src e = v)) ↔
          ∃ idx : Fin Δ, actInc v idx = some (e, isDst))
    (bm : Fin H → ℕ → Bool) :
    let isActEdge : Fin E → Bool := fun e => !isFrozen (src e) && !isFrozen (dst e)
    let isTether : Fin E → Bool := fun e => isFrozen (src e) != isFrozen (dst e)
    let eMinEdge (e : Fin E) : ℕ := min (eV (src e)) (eV (dst e))
    let sumWEdge (e : Fin E) : ℕ :=
      ∑ x : Fin (2 ^ μ), if isActEdge e then width e (natToBits x.1) else 0
    let numCap (e : Fin E) : ℕ := sumWEdge e * K_1 + 2 ^ (μ - eMinEdge e) * F * B
    let denCap (e : Fin E) : ℕ := 2 ^ (μ - eMinEdge e) * K_1
    let contactLoadNat (e : Fin E) (c : ℕ) : ℕ :=
      ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal x.1 >>> eMinEdge e = c),
        if isActEdge e then width e (natToBits x.1) else 0
    let contactOverNat (e : Fin E) (c : ℕ) : Bool :=
      decide (contactLoadNat e c * denCap e > numCap e)
    let isBadNat (v : Fin H) (p : ℕ) : Bool :=
      bm v p ||
      (!isFrozen v &&
        (List.finRange Δ).any fun aIdx =>
          Option.elim (actInc v aIdx) false fun pr =>
            let e := pr.1; let isDst := pr.2
            let d := eV v - eMinEdge e
            let τc := θVal (bitsToNat (shift e)) >>> eMinEdge e
            (List.range (2 ^ d)).any fun subC =>
              let c := if isDst then ((p <<< d) ^^^ subC) ^^^ τc else (p <<< d) ^^^ subC
              contactOverNat e c)
    let edgeW (e : Fin E) (x : Fin (2 ^ μ)) : ℝ :=
      if isActEdge e then (width e (natToBits x.1) : ℝ) else 0
    let capE (e : Fin E) : ℝ :=
      ((∑ x : Fin (2 ^ μ), edgeW e x) / (2 ^ μ : ℝ)) *
        ((min (2 ^ eV (src e)) (2 ^ eV (dst e)) : ℕ) : ℝ) +
        ((F : ℝ) * (B : ℝ)) / (K_1 : ℝ)
    let contactOver (e : Fin E) (c : ℕ) : Prop :=
      (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal x.1 >>> eMinEdge e = c),
        edgeW e x) > capE e
    ∀ (v : Fin H) (p : Fin (2 ^ (μ - eV v))),
      (isBadNat v p.1 = true) ↔
        (bm v p.1 = true ∨
         ∃ (e : Fin E) (c : Fin (2 ^ (μ - eMinEdge e))),
           isTether e = false ∧ contactOver e c.1 ∧
           ((src e = v ∧ c.1 >>> (eV v - eMinEdge e) = p.1) ∨
            (dst e = v ∧ (c.1 ^^^ (θVal (bitsToNat (shift e)) >>> eMinEdge e)) >>> (eV v - eMinEdge e) = p.1))) := by
  intro isActEdge isTether eMinEdge sumWEdge numCap denCap contactLoadNat contactOverNat
    isBadNat edgeW capE contactOver v p
  have hco_iff : ∀ e c, contactOverNat e c = true ↔ contactOver e c := by
    intro e c
    dsimp only [contactOverNat, contactOver, capE]
    rw [decide_eq_true_eq, capE_eq_div hK1 eV heV_le src dst isActEdge width e]
    have hden_pos : (0 : ℝ) < (denCap e : ℝ) := by dsimp only [denCap]; positivity
    have hsum : (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal x.1 >>> eMinEdge e = c),
        edgeW e x) = (contactLoadNat e c : ℝ) := by
      dsimp only [edgeW, contactLoadNat]; push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      cases isActEdge e <;> simp
    rw [hsum, gt_iff_lt, gt_iff_lt, div_lt_iff₀ hden_pos]
    constructor
    · intro h
      have h' : ((numCap e : ℕ) : ℝ) < ((contactLoadNat e c * denCap e : ℕ) : ℝ) := Nat.cast_lt.mpr h
      rw [Nat.cast_mul] at h'; exact h'
    · intro h
      have h' : ((numCap e : ℕ) : ℝ) < ((contactLoadNat e c * denCap e : ℕ) : ℝ) := by
        rw [Nat.cast_mul]; exact h
      exact Nat.cast_lt.mp h'
  have hteth_iff_act : ∀ e, isTether e = false ↔ isActEdge e = true := by
    intro e
    have hnf := hnoFF e
    dsimp only [isTether, isActEdge]
    cases hs : isFrozen (src e) <;> cases hd : isFrozen (dst e) <;> simp_all
  have hshift_decomp : ∀ (d τc c : ℕ), c < 2 ^ (μ - (eV v - d)) →
      d ≤ eV v →
      ((c ^^^ τc) >>> d = p.1 ↔ ∃ subC < 2 ^ d, c = ((p.1 <<< d) ^^^ subC) ^^^ τc) := by
    intro d τc c hc hd
    constructor
    · intro h
      refine ⟨(c ^^^ τc) % 2 ^ d, Nat.mod_lt _ (Nat.two_pow_pos d), ?_⟩
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
      by_cases hkd : k < d
      · have hnd : ¬(d ≤ k) := by omega
        simp only [decide_eq_true hkd, decide_eq_false hnd, Bool.false_and, Bool.true_and, Bool.false_xor]
        cases Nat.testBit c k <;> cases Nat.testBit τc k <;> rfl
      · have hdk : d ≤ k := by omega
        have htb := congrArg (fun n => Nat.testBit n (k - d)) h
        simp only [Nat.testBit_shiftRight, Nat.testBit_xor] at htb
        have hidx : d + (k - d) = k := by omega
        rw [hidx] at htb
        simp only [decide_eq_false hkd, decide_eq_true hdk, Bool.false_and, Bool.true_and, Bool.xor_false, ← htb]
        cases Nat.testBit c k <;> cases Nat.testBit τc k <;> rfl
    · rintro ⟨subC, hsubC, rfl⟩
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      simp only [Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_shiftLeft]
      have h1 : d ≤ d + k := by omega
      have h2 : ¬(d + k < d) := by omega
      have h3 : Nat.testBit subC (d + k) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hsubC (Nat.pow_le_pow_right (by omega) h1))
      simp [h1, h3]
  have hshift_zero : ∀ (d c : ℕ), c < 2 ^ (μ - (eV v - d)) → d ≤ eV v →
      (c >>> d = p.1 ↔ ∃ subC < 2 ^ d, c = (p.1 <<< d) ^^^ subC) := by
    intro d c hc hd
    have h := hshift_decomp d 0 c hc hd
    simpa [Nat.xor_zero] using h
  dsimp only [isBadNat]
  rw [Bool.or_eq_true]
  apply or_congr_right
  rw [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true]
  constructor
  · rintro ⟨hfr, aIdx, _, hany⟩
    cases ha : actInc v aIdx with
    | none => rw [ha] at hany; simp at hany
    | some pr =>
      rw [ha] at hany; dsimp only [Option.elim] at hany
      rw [List.any_eq_true] at hany
      rcases hany with ⟨subC, hsubC_mem, hco⟩
      have hsubC : subC < 2 ^ (eV v - eMinEdge pr.1) := List.mem_range.mp hsubC_mem
      have hact_end := (hactInc_iff v hfr pr.1 pr.2).mpr ⟨aIdx, ha⟩
      have hteth : isTether pr.1 = false := (hteth_iff_act pr.1).mpr hact_end.1
      set d := eV v - eMinEdge pr.1
      set τc := θVal (bitsToNat (shift pr.1)) >>> eMinEdge pr.1
      have hd_le : eMinEdge pr.1 ≤ eV v := by
        dsimp only [eMinEdge]
        cases hdst : pr.2
        · rw [hdst] at hact_end; simp only [Bool.false_eq_true, ↓reduceIte] at hact_end
          rw [hact_end.2]; exact min_le_left _ _
        · rw [hdst] at hact_end; simp only [↓reduceIte] at hact_end
          rw [hact_end.2]; exact min_le_right _ _
      have heV_sub : eV v - d = eMinEdge pr.1 := by omega
      have hτ_lt : τc < 2 ^ (μ - eMinEdge pr.1) := by
        dsimp only [τc]
        rw [Nat.shiftRight_eq_div_pow]
        have hlt := hθ_lt ⟨bitsToNat (shift pr.1), bitsToNat_lt _⟩
        have hpow : 2 ^ eMinEdge pr.1 * 2 ^ (μ - eMinEdge pr.1) = 2 ^ μ := by
          rw [← pow_add]; congr 1; have := heV_le v; omega
        exact Nat.div_lt_of_lt_mul (hpow.symm ▸ hlt)
      have hp_sh_lt : (p.1 <<< d) ^^^ subC < 2 ^ (μ - eMinEdge pr.1) := by
        have hpow : 2 ^ (μ - eV v) * 2 ^ d = 2 ^ (μ - eMinEdge pr.1) := by
          rw [← pow_add]; congr 1; have := heV_le v; omega
        have h1 : p.1 <<< d < 2 ^ (μ - eMinEdge pr.1) := by
          rw [Nat.shiftLeft_eq, ← hpow]; exact Nat.mul_lt_mul_of_pos_right p.2 (Nat.two_pow_pos d)
        have h2 : subC < 2 ^ (μ - eMinEdge pr.1) :=
          lt_of_lt_of_le hsubC (Nat.pow_le_pow_right (by omega) (by have := heV_le v; omega))
        exact Nat.xor_lt_two_pow h1 h2
      cases hdst : pr.2
      · rw [hdst] at hco hact_end
        refine ⟨pr.1, ⟨(p.1 <<< d) ^^^ subC, hp_sh_lt⟩, hteth, (hco_iff _ _).mp hco, Or.inl ⟨hact_end.2, ?_⟩⟩
        exact (hshift_zero d _ (heV_sub.symm ▸ hp_sh_lt) (by omega)).mpr ⟨subC, hsubC, rfl⟩
      · rw [hdst] at hco hact_end
        have hc_lt : ((p.1 <<< d) ^^^ subC) ^^^ τc < 2 ^ (μ - eMinEdge pr.1) :=
          Nat.xor_lt_two_pow hp_sh_lt hτ_lt
        refine ⟨pr.1, ⟨((p.1 <<< d) ^^^ subC) ^^^ τc, hc_lt⟩, hteth, (hco_iff _ _).mp hco, Or.inr ⟨hact_end.2, ?_⟩⟩
        exact (hshift_decomp d τc _ (heV_sub.symm ▸ hc_lt) (by omega)).mpr ⟨subC, hsubC, rfl⟩
  · rintro ⟨e, c, hteth, hco, hdir⟩
    have hact : isActEdge e = true := (hteth_iff_act e).mp hteth
    have hfr : isFrozen v = false := by
      dsimp only [isActEdge] at hact
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hact
      rcases hdir with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hact.1
      · exact hact.2
    refine ⟨hfr, ?_⟩
    set d := eV v - eMinEdge e
    set τc := θVal (bitsToNat (shift e)) >>> eMinEdge e
    rcases hdir with ⟨hsrc, hsh⟩ | ⟨hdst, hsh⟩
    · have hd_le : eMinEdge e ≤ eV v := hsrc ▸ min_le_left _ _
      have heV_sub : eV v - d = eMinEdge e := by omega
      rcases (hactInc_iff v hfr e false).mp ⟨hact, hsrc⟩ with ⟨aIdx, ha⟩
      rcases (hshift_zero d c.1 (heV_sub.symm ▸ c.2) (by omega)).mp hsh with ⟨subC, hsubC, hceq⟩
      refine ⟨aIdx, List.mem_finRange aIdx, ?_⟩
      rw [ha]; dsimp only [Option.elim]
      rw [List.any_eq_true]
      refine ⟨subC, List.mem_range.mpr hsubC, ?_⟩
      rw [← hceq]; exact (hco_iff e c.1).mpr hco
    · have hd_le : eMinEdge e ≤ eV v := hdst ▸ min_le_right _ _
      have heV_sub : eV v - d = eMinEdge e := by omega
      rcases (hactInc_iff v hfr e true).mp ⟨hact, hdst⟩ with ⟨aIdx, ha⟩
      rcases (hshift_decomp d τc c.1 (heV_sub.symm ▸ c.2) (by omega)).mp hsh with ⟨subC, hsubC, hceq⟩
      refine ⟨aIdx, List.mem_finRange aIdx, ?_⟩
      rw [ha]; dsimp only [Option.elim]
      rw [List.any_eq_true]
      refine ⟨subC, List.mem_range.mpr hsubC, ?_⟩
      rw [← hceq]; exact (hco_iff e c.1).mpr hco

private lemma sum_units_active_le {H E μ Δ u S_scale B F Y : ℕ}
    (hu : 1 ≤ u) (hS : 1 ≤ S_scale) (hY : 1 ≤ Y) (hY_dvd : Y ∣ F)
    (isFrozen : Fin H → Bool) (src dst : Fin E → Fin H)
    (shift : Fin E → (Fin μ → Bool)) (width : Fin E → (Fin μ → Bool) → ℕ)
    (loadNat : Fin H → (Fin μ → Bool) → ℕ)
    (actInc : Fin H → Fin Δ → Option (Fin E × Bool))
    (hactInc_iff : ∀ v : Fin H, isFrozen v = false →
      ∀ (e : Fin E) (isDst : Bool),
        ((!isFrozen (src e) && !isFrozen (dst e)) = true ∧ (if isDst then dst e = v else src e = v)) ↔
          ∃ idx : Fin Δ, actInc v idx = some (e, isDst))
    (hactInc_inj : ∀ v idx₁ idx₂ p, actInc v idx₁ = some p → actInc v idx₂ = some p → idx₁ = idx₂)
    (hload_ge : ∀ v x, isFrozen v = false →
      S_scale * ((∑ e ∈ Finset.univ.filter (fun e => src e = v), width e x) +
                 (∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e (xorVec x (shift e)))) ≤
        loadNat v x)
    (v : Fin H) (hv : isFrozen v = false) (S : Finset (Fin (2 ^ μ)))
    (hload_sum : (∑ x ∈ S, loadNat v (natToBits x.1)) ≤ (3 * F / Y) * S_scale * B) :
    (∑ x ∈ S, ∑ aIdx : Fin Δ,
      Option.elim (actInc v aIdx) 0 fun pr =>
        (if pr.2 then width pr.1 (xorVec (natToBits x.1) (shift pr.1)) else width pr.1 (natToBits x.1)) / u) ≤
      (3 * F * B) / (Y * u) := by
  have hper_x : ∀ x : Fin μ → Bool,
      (∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) 0 fun pr =>
        (if pr.2 then width pr.1 (xorVec x (shift pr.1)) else width pr.1 x) / u) * u ≤
      (∑ e ∈ Finset.univ.filter (fun e => src e = v), width e x) +
      (∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e (xorVec x (shift e))) := by
    intro x
    rw [Finset.sum_mul]
    have hle1 : (∑ aIdx : Fin Δ, (Option.elim (actInc v aIdx) 0 fun pr =>
        (if pr.2 then width pr.1 (xorVec x (shift pr.1)) else width pr.1 x) / u) * u) ≤
      ∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) 0 fun pr =>
        if pr.2 then width pr.1 (xorVec x (shift pr.1)) else width pr.1 x := by
      refine Finset.sum_le_sum fun aIdx _ => ?_
      cases actInc v aIdx with
      | none => simp
      | some pr => exact Nat.div_mul_le_self _ _
    refine le_trans hle1 ?_
    let fOut : Fin E → ℕ := fun e => width e x
    let fIn : Fin E → ℕ := fun e => width e (xorVec x (shift e))
    set A0 := Finset.univ.filter (fun aIdx : Fin Δ => ∃ e, actInc v aIdx = some (e, false))
    set A1 := Finset.univ.filter (fun aIdx : Fin Δ => ∃ e, actInc v aIdx = some (e, true))
    have hdisj : Disjoint A0 A1 := by
      rw [Finset.disjoint_left]
      intro a ha0 ha1
      rcases (Finset.mem_filter.mp ha0).2 with ⟨e0, h0⟩
      rcases (Finset.mem_filter.mp ha1).2 with ⟨e1, h1⟩
      rw [h0] at h1; cases h1
    have hsum_split : (∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) 0 fun pr =>
        if pr.2 then fIn pr.1 else fOut pr.1) =
        (∑ aIdx ∈ A0, Option.elim (actInc v aIdx) 0 fun pr => if pr.2 then fIn pr.1 else fOut pr.1) +
        (∑ aIdx ∈ A1, Option.elim (actInc v aIdx) 0 fun pr => if pr.2 then fIn pr.1 else fOut pr.1) := by
      rw [← Finset.sum_union hdisj]
      refine (Finset.sum_subset (Finset.subset_univ _) fun aIdx _ hnot => ?_).symm
      cases ha : actInc v aIdx with
      | none => rfl
      | some pr =>
        exfalso; apply hnot; rw [Finset.mem_union]
        cases h2 : pr.2
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, pr.1, h2 ▸ ha⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, pr.1, h2 ▸ ha⟩)
    rw [hsum_split]
    have hsum_A0 : (∑ aIdx ∈ A0, Option.elim (actInc v aIdx) 0 fun pr => if pr.2 then fIn pr.1 else fOut pr.1) ≤
        ∑ e ∈ Finset.univ.filter (fun e : Fin E => src e = v), fOut e := by
      by_cases hE : E = 0
      · subst hE
        have hA0 : A0 = ∅ := by
          ext a; simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨e, _⟩; exact Fin.elim0 e
        rw [hA0]; simp
      · have hEpos : 0 < E := Nat.pos_of_ne_zero hE
        let φ : Fin Δ → Fin E := fun aIdx => Option.elim (actInc v aIdx) ⟨0, hEpos⟩ Prod.fst
        have hsub : A0.image φ ⊆ Finset.univ.filter (fun e : Fin E => src e = v) := by
          intro e he
          rcases Finset.mem_image.mp he with ⟨aIdx, ha0, rfl⟩
          rcases (Finset.mem_filter.mp ha0).2 with ⟨e', he'⟩
          have hφ : φ aIdx = e' := by dsimp only [φ]; rw [he']; rfl
          rw [hφ, Finset.mem_filter]
          have h1 := (hactInc_iff v hv e' false).mpr ⟨aIdx, he'⟩
          exact ⟨Finset.mem_univ _, h1.2⟩
        have hinj : Set.InjOn φ ↑A0 := by
          intro a₁ ha₁ a₂ ha₂ hfeq
          rcases (Finset.mem_filter.mp ha₁).2 with ⟨e₁, he₁⟩
          rcases (Finset.mem_filter.mp ha₂).2 with ⟨e₂, he₂⟩
          have h1 : φ a₁ = e₁ := by dsimp only [φ]; rw [he₁]; rfl
          have h2 : φ a₂ = e₂ := by dsimp only [φ]; rw [he₂]; rfl
          rw [h1, h2] at hfeq; subst hfeq
          exact hactInc_inj v a₁ a₂ (e₁, false) he₁ he₂
        calc (∑ aIdx ∈ A0, Option.elim (actInc v aIdx) 0 fun pr => if pr.2 then fIn pr.1 else fOut pr.1)
            = ∑ aIdx ∈ A0, fOut (φ aIdx) := by
                refine Finset.sum_congr rfl fun aIdx ha0 => ?_
                rcases (Finset.mem_filter.mp ha0).2 with ⟨e', he'⟩
                dsimp only [φ]; rw [he']; rfl
          _ = ∑ e ∈ A0.image φ, fOut e := (Finset.sum_image hinj).symm
          _ ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin E => src e = v), fOut e :=
                Finset.sum_le_sum_of_subset hsub
    have hsum_A1 : (∑ aIdx ∈ A1, Option.elim (actInc v aIdx) 0 fun pr => if pr.2 then fIn pr.1 else fOut pr.1) ≤
        ∑ e ∈ Finset.univ.filter (fun e : Fin E => dst e = v), fIn e := by
      by_cases hE : E = 0
      · subst hE
        have hA1 : A1 = ∅ := by
          ext a; simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨e, _⟩; exact Fin.elim0 e
        rw [hA1]; simp
      · have hEpos : 0 < E := Nat.pos_of_ne_zero hE
        let φ : Fin Δ → Fin E := fun aIdx => Option.elim (actInc v aIdx) ⟨0, hEpos⟩ Prod.fst
        have hsub : A1.image φ ⊆ Finset.univ.filter (fun e : Fin E => dst e = v) := by
          intro e he
          rcases Finset.mem_image.mp he with ⟨aIdx, ha1, rfl⟩
          rcases (Finset.mem_filter.mp ha1).2 with ⟨e', he'⟩
          have hφ : φ aIdx = e' := by dsimp only [φ]; rw [he']; rfl
          rw [hφ, Finset.mem_filter]
          have h1 := (hactInc_iff v hv e' true).mpr ⟨aIdx, he'⟩
          exact ⟨Finset.mem_univ _, h1.2⟩
        have hinj : Set.InjOn φ ↑A1 := by
          intro a₁ ha₁ a₂ ha₂ hfeq
          rcases (Finset.mem_filter.mp ha₁).2 with ⟨e₁, he₁⟩
          rcases (Finset.mem_filter.mp ha₂).2 with ⟨e₂, he₂⟩
          have h1 : φ a₁ = e₁ := by dsimp only [φ]; rw [he₁]; rfl
          have h2 : φ a₂ = e₂ := by dsimp only [φ]; rw [he₂]; rfl
          rw [h1, h2] at hfeq; subst hfeq
          exact hactInc_inj v a₁ a₂ (e₁, true) he₁ he₂
        calc (∑ aIdx ∈ A1, Option.elim (actInc v aIdx) 0 fun pr => if pr.2 then fIn pr.1 else fOut pr.1)
            = ∑ aIdx ∈ A1, fIn (φ aIdx) := by
                refine Finset.sum_congr rfl fun aIdx ha1 => ?_
                rcases (Finset.mem_filter.mp ha1).2 with ⟨e', he'⟩
                dsimp only [φ]; rw [he']; rfl
          _ = ∑ e ∈ A1.image φ, fIn e := (Finset.sum_image hinj).symm
          _ ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin E => dst e = v), fIn e :=
                Finset.sum_le_sum_of_subset hsub
    exact add_le_add hsum_A0 hsum_A1
  have hmul : (∑ x ∈ S, ∑ aIdx : Fin Δ,
      Option.elim (actInc v aIdx) 0 fun pr =>
        (if pr.2 then width pr.1 (xorVec (natToBits x.1) (shift pr.1)) else width pr.1 (natToBits x.1)) / u) *
      (Y * u) ≤ 3 * F * B := by
    have h1 : S_scale * ((∑ x ∈ S, ∑ aIdx : Fin Δ,
        Option.elim (actInc v aIdx) 0 fun pr =>
          (if pr.2 then width pr.1 (xorVec (natToBits x.1) (shift pr.1)) else width pr.1 (natToBits x.1)) / u) * u) ≤
        ∑ x ∈ S, loadNat v (natToBits x.1) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ =>
        le_trans (Nat.mul_le_mul_left S_scale (hper_x (natToBits x.1))) (hload_ge v (natToBits x.1) hv)
    have h2 : S_scale * ((∑ x ∈ S, ∑ aIdx : Fin Δ,
        Option.elim (actInc v aIdx) 0 fun pr =>
          (if pr.2 then width pr.1 (xorVec (natToBits x.1) (shift pr.1)) else width pr.1 (natToBits x.1)) / u) * u) ≤
        S_scale * ((3 * F / Y) * B) := by
      calc _ ≤ (3 * F / Y) * S_scale * B := le_trans h1 hload_sum
        _ = S_scale * ((3 * F / Y) * B) := by ring
    have h3 := Nat.le_of_mul_le_mul_left h2 (by omega : 0 < S_scale)
    have hY_dvd3 : Y ∣ 3 * F := dvd_mul_of_dvd_right hY_dvd 3
    calc (∑ x ∈ S, ∑ aIdx : Fin Δ,
          Option.elim (actInc v aIdx) 0 fun pr =>
            (if pr.2 then width pr.1 (xorVec (natToBits x.1) (shift pr.1)) else width pr.1 (natToBits x.1)) / u) *
          (Y * u)
        = ((∑ x ∈ S, ∑ aIdx : Fin Δ,
            Option.elim (actInc v aIdx) 0 fun pr =>
              (if pr.2 then width pr.1 (xorVec (natToBits x.1) (shift pr.1)) else width pr.1 (natToBits x.1)) / u) * u) * Y := by ring
      _ ≤ ((3 * F / Y) * B) * Y := Nat.mul_le_mul_right Y h3
      _ = ((3 * F / Y) * Y) * B := by ring
      _ = 3 * F * B := by rw [Nat.div_mul_cancel hY_dvd3]
  exact Nat.le_div_iff_mul_le (Nat.mul_pos hY hu) |>.mpr hmul

private lemma active_deg_and_full_deg {H E Δ D_full : ℕ} (hΔD : Δ ≤ D_full)
    (isFrozen : Fin H → Bool) (src dst : Fin E → Fin H)
    (actInc : Fin H → Fin Δ → Option (Fin E × Bool))
    (tethInc : Fin H → Fin D_full → Option (Fin E × Bool))
    (hnoFF : ∀ e : Fin E, ¬(isFrozen (src e) = true ∧ isFrozen (dst e) = true))
    (hactInc_iff : ∀ v : Fin H, isFrozen v = false →
      ∀ (e : Fin E) (isDst : Bool),
        ((!isFrozen (src e) && !isFrozen (dst e)) = true ∧ (if isDst then dst e = v else src e = v)) ↔
          ∃ idx : Fin Δ, actInc v idx = some (e, isDst))
    (htethInc_iff : ∀ v : Fin H,
      ∀ (e : Fin E) (isDst : Bool),
        ((isFrozen (src e) != isFrozen (dst e)) = true ∧ (if isDst then dst e = v else src e = v)) ↔
          ∃ idx : Fin D_full, tethInc v idx = some (e, isDst)) :
    let isTether : Fin E → Bool := fun e => isFrozen (src e) != isFrozen (dst e)
    (∀ v : Fin H,
      (Finset.univ.filter (fun e => isTether e = false ∧ src e = v)).card +
      (Finset.univ.filter (fun e => isTether e = false ∧ dst e = v)).card ≤ Δ) ∧
    (∀ v : Fin H,
      (Finset.univ.filter (fun e => src e = v)).card +
      (Finset.univ.filter (fun e => dst e = v)).card ≤ 2 * D_full) := by
  intro isTether
  have hteth_iff_act : ∀ e, isTether e = false ↔ (!isFrozen (src e) && !isFrozen (dst e)) = true := by
    intro e; have hnf := hnoFF e
    dsimp only [isTether]
    cases hs : isFrozen (src e) <;> cases hd : isFrozen (dst e) <;> simp_all
  have hact : ∀ v : Fin H,
      (Finset.univ.filter (fun e => isTether e = false ∧ src e = v)).card +
      (Finset.univ.filter (fun e => isTether e = false ∧ dst e = v)).card ≤ Δ := by
    intro v
    by_cases hfr : isFrozen v = true
    · have h0 : Finset.univ.filter (fun e => isTether e = false ∧ src e = v) = ∅ := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨ht, hs⟩; rw [hteth_iff_act] at ht; simp [hs, hfr] at ht
      have h1 : Finset.univ.filter (fun e => isTether e = false ∧ dst e = v) = ∅ := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨ht, hd⟩; rw [hteth_iff_act] at ht; simp [hd, hfr] at ht
      rw [h0, h1]; simp
    · have hv : isFrozen v = false := Bool.eq_false_iff.mpr hfr
      let S := (Finset.univ.filter (fun e => isTether e = false ∧ src e = v)).image (fun e => (e, false)) ∪
               (Finset.univ.filter (fun e => isTether e = false ∧ dst e = v)).image (fun e => (e, true))
      have hdisj : Disjoint
          ((Finset.univ.filter (fun e => isTether e = false ∧ src e = v)).image (fun e => (e, false)))
          ((Finset.univ.filter (fun e => isTether e = false ∧ dst e = v)).image (fun e => (e, true))) := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨e1, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨e2, _, h2⟩
        cases h2
      have hcardS : S.card =
          (Finset.univ.filter (fun e => isTether e = false ∧ src e = v)).card +
          (Finset.univ.filter (fun e => isTether e = false ∧ dst e = v)).card := by
        rw [Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
            Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
      have hsub : S.image some ⊆ Finset.univ.image (actInc v) := by
        intro o ho
        rcases Finset.mem_image.mp ho with ⟨p, hp, rfl⟩
        rw [Finset.mem_union] at hp
        rcases hp with hp | hp
        · rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
          rw [Finset.mem_filter] at he
          rcases (hactInc_iff v hv e false).mp ⟨(hteth_iff_act e).mp he.2.1, he.2.2⟩ with ⟨idx, hidx⟩
          exact Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, hidx⟩
        · rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
          rw [Finset.mem_filter] at he
          rcases (hactInc_iff v hv e true).mp ⟨(hteth_iff_act e).mp he.2.1, he.2.2⟩ with ⟨idx, hidx⟩
          exact Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, hidx⟩
      calc (Finset.univ.filter (fun e => isTether e = false ∧ src e = v)).card +
           (Finset.univ.filter (fun e => isTether e = false ∧ dst e = v)).card
          = S.card := hcardS.symm
        _ = (S.image some).card := (Finset.card_image_of_injective S (Option.some_injective _)).symm
        _ ≤ (Finset.univ.image (actInc v)).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin Δ)).card := Finset.card_image_le
        _ = Δ := by simp
  have hteth : ∀ v : Fin H,
      (Finset.univ.filter (fun e => isTether e = true ∧ src e = v)).card +
      (Finset.univ.filter (fun e => isTether e = true ∧ dst e = v)).card ≤ D_full := by
    intro v
    let S := (Finset.univ.filter (fun e => isTether e = true ∧ src e = v)).image (fun e => (e, false)) ∪
             (Finset.univ.filter (fun e => isTether e = true ∧ dst e = v)).image (fun e => (e, true))
    have hdisj : Disjoint
        ((Finset.univ.filter (fun e => isTether e = true ∧ src e = v)).image (fun e => (e, false)))
        ((Finset.univ.filter (fun e => isTether e = true ∧ dst e = v)).image (fun e => (e, true))) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨e1, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨e2, _, h2⟩
      cases h2
    have hcardS : S.card =
        (Finset.univ.filter (fun e => isTether e = true ∧ src e = v)).card +
        (Finset.univ.filter (fun e => isTether e = true ∧ dst e = v)).card := by
      rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
          Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    have hsub : S.image some ⊆ Finset.univ.image (tethInc v) := by
      intro o ho
      rcases Finset.mem_image.mp ho with ⟨p, hp, rfl⟩
      rw [Finset.mem_union] at hp
      rcases hp with hp | hp
      · rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
        rw [Finset.mem_filter] at he
        rcases (htethInc_iff v e false).mp ⟨he.2.1, he.2.2⟩ with ⟨idx, hidx⟩
        exact Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, hidx⟩
      · rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
        rw [Finset.mem_filter] at he
        rcases (htethInc_iff v e true).mp ⟨he.2.1, he.2.2⟩ with ⟨idx, hidx⟩
        exact Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, hidx⟩
    calc (Finset.univ.filter (fun e => isTether e = true ∧ src e = v)).card +
         (Finset.univ.filter (fun e => isTether e = true ∧ dst e = v)).card
        = S.card := hcardS.symm
      _ = (S.image some).card := (Finset.card_image_of_injective S (Option.some_injective _)).symm
      _ ≤ (Finset.univ.image (tethInc v)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin D_full)).card := Finset.card_image_le
      _ = D_full := by simp
  refine ⟨hact, fun v => ?_⟩
  have hsp1 : (Finset.univ.filter (fun e => src e = v)).card =
      (Finset.univ.filter (fun e => isTether e = false ∧ src e = v)).card +
      (Finset.univ.filter (fun e => isTether e = true ∧ src e = v)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases isTether e <;> simp
    · rw [Finset.disjoint_left]; intro e h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1.1] at h2; exact Bool.false_ne_true h2.1
  have hsp2 : (Finset.univ.filter (fun e => dst e = v)).card =
      (Finset.univ.filter (fun e => isTether e = false ∧ dst e = v)).card +
      (Finset.univ.filter (fun e => isTether e = true ∧ dst e = v)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases isTether e <;> simp
    · rw [Finset.disjoint_left]; intro e h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1.1] at h2; exact Bool.false_ne_true h2.1
  have := hact v; have := hteth v; omega

private lemma qOfEdge_sum_lt_half {H E μ Δ K_1 F B Y : ℕ}
    (hK1 : 1 ≤ K_1) (hF : 1 ≤ F) (hB : 1 ≤ B) (hY_ge : 16 * K_1 + 2 ≤ Y)
    (isFrozen : Fin H → Bool) (src dst : Fin E → Fin H)
    (actInc : Fin H → Fin Δ → Option (Fin E × Bool))
    (hnoFF : ∀ e : Fin E, ¬(isFrozen (src e) = true ∧ isFrozen (dst e) = true))
    (hactInc_iff : ∀ v : Fin H, isFrozen v = false →
      ∀ (e : Fin E) (isDst : Bool),
        ((!isFrozen (src e) && !isFrozen (dst e)) = true ∧ (if isDst then dst e = v else src e = v)) ↔
          ∃ idx : Fin Δ, actInc v idx = some (e, isDst))
    (hactInc_inj : ∀ v idx₁ idx₂ p, actInc v idx₁ = some p → actInc v idx₂ = some p → idx₁ = idx₂)
    (eV : Fin H → ℕ) (heV_le : ∀ v, eV v ≤ μ) (s_c : ℕ)
    (hK1_eq : K_1 = Δ * 2 ^ (s_c / 2))
    (heV_act_smooth : ∀ e, (!isFrozen (src e) && !isFrozen (dst e)) = true →
      eV (src e) ≤ eV (dst e) + s_c / 2 ∧ eV (dst e) ≤ eV (src e) + s_c / 2)
    (width : Fin E → (Fin μ → Bool) → ℕ)
    (hcap_sum : ∀ v : Fin H,
      let isTether (e : Fin E) : Bool := isFrozen (src e) != isFrozen (dst e)
      let isActEdge (e : Fin E) : Bool := !isFrozen (src e) && !isFrozen (dst e)
      let edgeW (e : Fin E) (x : Fin (2 ^ μ)) : ℝ :=
        if isActEdge e then (width e (natToBits x.1) : ℝ) else 0
      let capE (e : Fin E) : ℝ :=
        ((∑ x : Fin (2 ^ μ), edgeW e x) / (2 ^ μ : ℝ)) *
          ((min (2 ^ eV (src e)) (2 ^ eV (dst e)) : ℕ) : ℝ) +
          ((F : ℝ) * (B : ℝ)) / (K_1 : ℝ)
      (∑ e ∈ Finset.univ.filter (fun e => isTether e = false ∧ src e = v),
        ((2 ^ eV v / min (2 ^ eV (src e)) (2 ^ eV (dst e)) : ℕ) : ℝ) * capE e) +
      (∑ e ∈ Finset.univ.filter (fun e => isTether e = false ∧ dst e = v),
        ((2 ^ eV v / min (2 ^ eV (src e)) (2 ^ eV (dst e)) : ℕ) : ℝ) * capE e) ≤
        2 * (F : ℝ) * (B : ℝ)) :
    let isActEdge (e : Fin E) : Bool := !isFrozen (src e) && !isFrozen (dst e)
    let eMinEdge (e : Fin E) : ℕ := min (eV (src e)) (eV (dst e))
    let sumWEdge (e : Fin E) : ℕ :=
      ∑ x : Fin (2 ^ μ), if isActEdge e then width e (natToBits x.1) else 0
    let numCap (e : Fin E) : ℕ := sumWEdge e * K_1 + 2 ^ (μ - eMinEdge e) * F * B
    let denCap (e : Fin E) : ℕ := 2 ^ (μ - eMinEdge e) * K_1
    let qOfEdge (e : Fin E) : ℕ :=
      (numCap e * Y + denCap e * (8 * F * B) - 1) / (denCap e * (8 * F * B))
    (∀ e, 1 ≤ qOfEdge e) ∧
    (∀ v, isFrozen v = false →
      (∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) 0 fun pr =>
        2 ^ (eV v - eMinEdge pr.1) * qOfEdge pr.1) < Y / 2) := by
  intro isActEdge eMinEdge sumWEdge numCap denCap qOfEdge
  have hY_pos : 1 ≤ Y := by omega
  have hden_pos : ∀ e, 1 ≤ denCap e * (8 * F * B) := fun e => by
    dsimp only [denCap]
    have : 1 ≤ 2 ^ (μ - eMinEdge e) := Nat.one_le_two_pow
    have : 1 ≤ 8 * F * B := by nlinarith
    exact Nat.mul_pos (Nat.mul_pos (by omega) hK1) (by omega)
  have hnum_pos : ∀ e, 1 ≤ numCap e * Y := fun e => by
    dsimp only [numCap]
    have : 1 ≤ 2 ^ (μ - eMinEdge e) := Nat.one_le_two_pow
    have : 1 ≤ 2 ^ (μ - eMinEdge e) * F * B := Nat.mul_pos (Nat.mul_pos (by omega) hF) hB
    exact Nat.mul_pos (by omega) hY_pos
  have hq_pos : ∀ e, 1 ≤ qOfEdge e := fun e => by
    dsimp only [qOfEdge]
    have hd := hden_pos e; have hn := hnum_pos e
    exact Nat.div_pos (by omega) hd
  refine ⟨hq_pos, fun v hv => ?_⟩
  let edgeW (e : Fin E) (x : Fin (2 ^ μ)) : ℝ :=
    if isActEdge e then (width e (natToBits x.1) : ℝ) else 0
  let capE (e : Fin E) : ℝ :=
    ((∑ x : Fin (2 ^ μ), edgeW e x) / (2 ^ μ : ℝ)) *
      ((min (2 ^ eV (src e)) (2 ^ eV (dst e)) : ℕ) : ℝ) +
      ((F : ℝ) * (B : ℝ)) / (K_1 : ℝ)
  have hq_real_lt : ∀ e, (qOfEdge e : ℝ) < capE e * (Y : ℝ) / (8 * (F : ℝ) * (B : ℝ)) + 1 := by
    intro e
    have hcap := capE_eq_div (F := F) (B := B) hK1 eV heV_le src dst isActEdge width e
    dsimp only [capE, edgeW]; rw [hcap]
    set D := denCap e * (8 * F * B)
    have hD_pos : 0 < D := hden_pos e
    have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    have hmul_lt : qOfEdge e * D < numCap e * Y + D := by
      have h1 : qOfEdge e * D ≤ numCap e * Y + D - 1 := Nat.div_mul_le_self _ _
      have h2 := hnum_pos e
      omega
    have hmul_r : (qOfEdge e : ℝ) * (D : ℝ) < (numCap e : ℝ) * (Y : ℝ) + (D : ℝ) := by
      have h' : ((qOfEdge e * D : ℕ) : ℝ) < ((numCap e * Y + D : ℕ) : ℝ) := by exact_mod_cast hmul_lt
      push_cast at h' ⊢; linarith
    have hden_rpos : (0 : ℝ) < (denCap e : ℝ) := by dsimp only [denCap]; positivity
    have h8_rpos : (0 : ℝ) < 8 * (F : ℝ) * (B : ℝ) := by positivity
    have hD_eq : (D : ℝ) = (denCap e : ℝ) * (8 * (F : ℝ) * (B : ℝ)) := by
      dsimp only [D]; push_cast; ring
    rw [hD_eq] at hmul_r
    rw [div_mul_eq_mul_div, div_div]
    have hlt_q : (qOfEdge e : ℝ) < ((numCap e : ℝ) * (Y : ℝ) + (denCap e : ℝ) * (8 * (F : ℝ) * (B : ℝ))) /
        ((denCap e : ℝ) * (8 * (F : ℝ) * (B : ℝ))) :=
      (lt_div_iff₀ (mul_pos hden_rpos h8_rpos)).mpr hmul_r
    rw [add_div, div_self (ne_of_gt (mul_pos hden_rpos h8_rpos))] at hlt_q
    exact hlt_q
  have hsum_contacts : (∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) 0 fun pr =>
      2 ^ (eV v - eMinEdge pr.1)) ≤ K_1 := by
    calc (∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) 0 fun pr => 2 ^ (eV v - eMinEdge pr.1))
        ≤ ∑ _aIdx : Fin Δ, 2 ^ (s_c / 2) := by
            refine Finset.sum_le_sum fun aIdx _ => ?_
            cases ha : actInc v aIdx with
            | none => exact Nat.zero_le _
            | some pr =>
              dsimp only [Option.elim]
              have h1 := (hactInc_iff v hv pr.1 pr.2).mpr ⟨aIdx, ha⟩
              have hsm := heV_act_smooth pr.1 h1.1
              have hdiff : eV v - eMinEdge pr.1 ≤ s_c / 2 := by
                dsimp only [eMinEdge]
                cases h2 : pr.2
                · rw [h2] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
                  rw [← h1.2]; omega
                · rw [h2] at h1; simp only [↓reduceIte] at h1
                  rw [← h1.2]; omega
              exact Nat.pow_le_pow_right (by omega) hdiff
      _ = Δ * 2 ^ (s_c / 2) := by simp
      _ = K_1 := hK1_eq.symm
  -- Compare `∑ aIdx, 2^(eV v - eMin) * capE` with `hcap_sum v`
  have hsum_cap_le : (∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) (0 : ℝ) fun pr =>
      ((2 ^ (eV v - eMinEdge pr.1) : ℕ) : ℝ) * capE pr.1) ≤ 2 * (F : ℝ) * (B : ℝ) := by
    have hpow_div : ∀ (e : Fin E), (src e = v ∨ dst e = v) →
        2 ^ (eV v - eMinEdge e) = 2 ^ eV v / min (2 ^ eV (src e)) (2 ^ eV (dst e)) := by
      intro e hinc
      have hmin : min (2 ^ eV (src e)) (2 ^ eV (dst e)) = 2 ^ eMinEdge e := by
        dsimp only [eMinEdge]
        by_cases h : eV (src e) ≤ eV (dst e)
        · rw [min_eq_left h, min_eq_left (Nat.pow_le_pow_right (by omega) h)]
        · rw [min_eq_right (le_of_not_ge h), min_eq_right (Nat.pow_le_pow_right (by omega) (le_of_not_ge h))]
      have hle : eMinEdge e ≤ eV v := by
        dsimp only [eMinEdge]
        rcases hinc with rfl | rfl
        · exact min_le_left _ _
        · exact min_le_right _ _
      rw [hmin, ← Nat.pow_sub_mul_pow 2 hle, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    have hteth_iff : ∀ e, (isFrozen (src e) != isFrozen (dst e)) = false ↔ isActEdge e = true := by
      intro e; have := hnoFF e; dsimp only [isActEdge]
      cases hs : isFrozen (src e) <;> cases hd : isFrozen (dst e) <;> simp_all
    set A0 := Finset.univ.filter (fun aIdx : Fin Δ => ∃ e, actInc v aIdx = some (e, false))
    set A1 := Finset.univ.filter (fun aIdx : Fin Δ => ∃ e, actInc v aIdx = some (e, true))
    have hdisj : Disjoint A0 A1 := by
      rw [Finset.disjoint_left]; intro a h0 h1
      rcases (Finset.mem_filter.mp h0).2 with ⟨e0, he0⟩
      rcases (Finset.mem_filter.mp h1).2 with ⟨e1, he1⟩
      rw [he0] at he1; cases he1
    let gVal : Fin Δ → ℝ := fun aIdx =>
      Option.elim (actInc v aIdx) 0 fun pr => ((2 ^ (eV v - eMinEdge pr.1) : ℕ) : ℝ) * capE pr.1
    have hsplit : (∑ aIdx : Fin Δ, gVal aIdx) = (∑ aIdx ∈ A0, gVal aIdx) + (∑ aIdx ∈ A1, gVal aIdx) := by
      rw [← Finset.sum_union hdisj]
      refine (Finset.sum_subset (Finset.subset_univ _) fun aIdx _ hnot => ?_).symm
      cases ha : actInc v aIdx with
      | none => dsimp only [gVal]; rw [ha]; rfl
      | some pr =>
        exfalso; apply hnot; rw [Finset.mem_union]
        cases h2 : pr.2
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, pr.1, h2 ▸ ha⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, pr.1, h2 ▸ ha⟩)
    have hnonneg : ∀ e : Fin E, 0 ≤ ((2 ^ eV v / min (2 ^ eV (src e)) (2 ^ eV (dst e)) : ℕ) : ℝ) * capE e := fun e => by
      apply mul_nonneg (Nat.cast_nonneg _)
      dsimp only [capE]
      apply add_nonneg
      · apply mul_nonneg (div_nonneg (Finset.sum_nonneg fun x _ => by dsimp only [edgeW]; split_ifs <;> positivity) (by positivity)) (Nat.cast_nonneg _)
      · positivity
    have hle0 : (∑ aIdx ∈ A0, gVal aIdx) ≤
        ∑ e ∈ Finset.univ.filter (fun e => (isFrozen (src e) != isFrozen (dst e)) = false ∧ src e = v),
          ((2 ^ eV v / min (2 ^ eV (src e)) (2 ^ eV (dst e)) : ℕ) : ℝ) * capE e := by
      by_cases hE : E = 0
      · subst hE
        have hA0 : A0 = ∅ := by
          ext a; simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨e, _⟩; exact Fin.elim0 e
        rw [hA0]; simp
      · have hEpos : 0 < E := Nat.pos_of_ne_zero hE
        let φ : Fin Δ → Fin E := fun aIdx => Option.elim (actInc v aIdx) ⟨0, hEpos⟩ Prod.fst
        have hsub : A0.image φ ⊆ Finset.univ.filter (fun e => (isFrozen (src e) != isFrozen (dst e)) = false ∧ src e = v) := by
          intro e he
          rcases Finset.mem_image.mp he with ⟨aIdx, ha0, rfl⟩
          rcases (Finset.mem_filter.mp ha0).2 with ⟨e', he'⟩
          have hφ : φ aIdx = e' := by dsimp only [φ]; rw [he']; rfl
          rw [hφ, Finset.mem_filter]
          have h1 := (hactInc_iff v hv e' false).mpr ⟨aIdx, he'⟩
          exact ⟨Finset.mem_univ _, (hteth_iff e').mpr h1.1, h1.2⟩
        have hinj : Set.InjOn φ ↑A0 := by
          intro a₁ ha₁ a₂ ha₂ hfeq
          rcases (Finset.mem_filter.mp ha₁).2 with ⟨e₁, he₁⟩
          rcases (Finset.mem_filter.mp ha₂).2 with ⟨e₂, he₂⟩
          have h1 : φ a₁ = e₁ := by dsimp only [φ]; rw [he₁]; rfl
          have h2 : φ a₂ = e₂ := by dsimp only [φ]; rw [he₂]; rfl
          rw [h1, h2] at hfeq; subst hfeq
          exact hactInc_inj v a₁ a₂ (e₁, false) he₁ he₂
        calc (∑ aIdx ∈ A0, gVal aIdx)
            = ∑ aIdx ∈ A0, ((2 ^ eV v / min (2 ^ eV (src (φ aIdx))) (2 ^ eV (dst (φ aIdx))) : ℕ) : ℝ) * capE (φ aIdx) := by
                refine Finset.sum_congr rfl fun aIdx ha0 => ?_
                rcases (Finset.mem_filter.mp ha0).2 with ⟨e', he'⟩
                have h1 := (hactInc_iff v hv e' false).mpr ⟨aIdx, he'⟩
                dsimp only [gVal, φ]; rw [he']; dsimp only [Option.elim]
                rw [hpow_div e' (Or.inl h1.2)]
          _ = ∑ e ∈ A0.image φ, ((2 ^ eV v / min (2 ^ eV (src e)) (2 ^ eV (dst e)) : ℕ) : ℝ) * capE e :=
                (Finset.sum_image (f := fun e => ((2 ^ eV v / min (2 ^ eV (src e)) (2 ^ eV (dst e)) : ℕ) : ℝ) * capE e) hinj).symm
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hnonneg e
    have hle1 : (∑ aIdx ∈ A1, gVal aIdx) ≤
        ∑ e ∈ Finset.univ.filter (fun e => (isFrozen (src e) != isFrozen (dst e)) = false ∧ dst e = v),
          ((2 ^ eV v / min (2 ^ eV (src e)) (2 ^ eV (dst e)) : ℕ) : ℝ) * capE e := by
      by_cases hE : E = 0
      · subst hE
        have hA1 : A1 = ∅ := by
          ext a; simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨e, _⟩; exact Fin.elim0 e
        rw [hA1]; simp
      · have hEpos : 0 < E := Nat.pos_of_ne_zero hE
        let φ : Fin Δ → Fin E := fun aIdx => Option.elim (actInc v aIdx) ⟨0, hEpos⟩ Prod.fst
        have hsub : A1.image φ ⊆ Finset.univ.filter (fun e => (isFrozen (src e) != isFrozen (dst e)) = false ∧ dst e = v) := by
          intro e he
          rcases Finset.mem_image.mp he with ⟨aIdx, ha1, rfl⟩
          rcases (Finset.mem_filter.mp ha1).2 with ⟨e', he'⟩
          have hφ : φ aIdx = e' := by dsimp only [φ]; rw [he']; rfl
          rw [hφ, Finset.mem_filter]
          have h1 := (hactInc_iff v hv e' true).mpr ⟨aIdx, he'⟩
          exact ⟨Finset.mem_univ _, (hteth_iff e').mpr h1.1, h1.2⟩
        have hinj : Set.InjOn φ ↑A1 := by
          intro a₁ ha₁ a₂ ha₂ hfeq
          rcases (Finset.mem_filter.mp ha₁).2 with ⟨e₁, he₁⟩
          rcases (Finset.mem_filter.mp ha₂).2 with ⟨e₂, he₂⟩
          have h1 : φ a₁ = e₁ := by dsimp only [φ]; rw [he₁]; rfl
          have h2 : φ a₂ = e₂ := by dsimp only [φ]; rw [he₂]; rfl
          rw [h1, h2] at hfeq; subst hfeq
          exact hactInc_inj v a₁ a₂ (e₁, true) he₁ he₂
        calc (∑ aIdx ∈ A1, gVal aIdx)
            = ∑ aIdx ∈ A1, ((2 ^ eV v / min (2 ^ eV (src (φ aIdx))) (2 ^ eV (dst (φ aIdx))) : ℕ) : ℝ) * capE (φ aIdx) := by
                refine Finset.sum_congr rfl fun aIdx ha1 => ?_
                rcases (Finset.mem_filter.mp ha1).2 with ⟨e', he'⟩
                have h1 := (hactInc_iff v hv e' true).mpr ⟨aIdx, he'⟩
                dsimp only [gVal, φ]; rw [he']; dsimp only [Option.elim]
                rw [hpow_div e' (Or.inr h1.2)]
          _ = ∑ e ∈ A1.image φ, ((2 ^ eV v / min (2 ^ eV (src e)) (2 ^ eV (dst e)) : ℕ) : ℝ) * capE e :=
                (Finset.sum_image (f := fun e => ((2 ^ eV v / min (2 ^ eV (src e)) (2 ^ eV (dst e)) : ℕ) : ℝ) * capE e) hinj).symm
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hnonneg e
    rw [hsplit]; exact le_trans (add_le_add hle0 hle1) (hcap_sum v)
  have htot_real : ((∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) 0 fun pr =>
      2 ^ (eV v - eMinEdge pr.1) * qOfEdge pr.1 : ℕ) : ℝ) ≤
      (Y : ℝ) / 4 + (K_1 : ℝ) := by
    have hle1 : ((∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) 0 fun pr =>
        2 ^ (eV v - eMinEdge pr.1) * qOfEdge pr.1 : ℕ) : ℝ) ≤
      (∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) (0 : ℝ) fun pr =>
        ((2 ^ (eV v - eMinEdge pr.1) : ℕ) : ℝ) *
          (capE pr.1 * (Y : ℝ) / (8 * (F : ℝ) * (B : ℝ)) + 1)) := by
      rw [Nat.cast_sum]
      refine Finset.sum_le_sum fun aIdx _ => ?_
      cases ha : actInc v aIdx with
      | none => simp
      | some pr =>
        dsimp only [Option.elim]
        rw [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (le_of_lt (hq_real_lt pr.1)) (Nat.cast_nonneg _)
    have hsplit_r : (∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) (0 : ℝ) fun pr =>
        ((2 ^ (eV v - eMinEdge pr.1) : ℕ) : ℝ) *
          (capE pr.1 * (Y : ℝ) / (8 * (F : ℝ) * (B : ℝ)) + 1)) =
      (∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) (0 : ℝ) fun pr =>
        ((2 ^ (eV v - eMinEdge pr.1) : ℕ) : ℝ) * capE pr.1) *
        ((Y : ℝ) / (8 * (F : ℝ) * (B : ℝ))) +
      ((∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) 0 fun pr =>
        2 ^ (eV v - eMinEdge pr.1) : ℕ) : ℝ) := by
      rw [Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun aIdx _ => ?_
      cases actInc v aIdx with
      | none => simp
      | some pr => dsimp only [Option.elim]; ring
    rw [hsplit_r] at hle1
    have h8FB : (0 : ℝ) < 8 * (F : ℝ) * (B : ℝ) := by positivity
    have hterm1 : (∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) (0 : ℝ) fun pr =>
        ((2 ^ (eV v - eMinEdge pr.1) : ℕ) : ℝ) * capE pr.1) *
        ((Y : ℝ) / (8 * (F : ℝ) * (B : ℝ))) ≤ (Y : ℝ) / 4 := by
      have := mul_le_mul_of_nonneg_right hsum_cap_le (div_nonneg (Nat.cast_nonneg Y) (le_of_lt h8FB))
      have hsimp : 2 * (F : ℝ) * (B : ℝ) * ((Y : ℝ) / (8 * (F : ℝ) * (B : ℝ))) = (Y : ℝ) / 4 := by
        field_simp; ring
      linarith
    have hterm2 : ((∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) 0 fun pr =>
        2 ^ (eV v - eMinEdge pr.1) : ℕ) : ℝ) ≤ (K_1 : ℝ) := Nat.cast_le.mpr hsum_contacts
    linarith
  have hlt_real : ((∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) 0 fun pr =>
      2 ^ (eV v - eMinEdge pr.1) * qOfEdge pr.1 : ℕ) : ℝ) < ((Y / 2 : ℕ) : ℝ) := by
    have hY_even : (Y : ℝ) / 2 ≤ ((Y / 2 : ℕ) : ℝ) + 1 / 2 := by
      have : Y ≤ 2 * (Y / 2) + 1 := by omega
      have h' : (Y : ℝ) ≤ 2 * ((Y / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hK_r : 16 * (K_1 : ℝ) + 2 ≤ (Y : ℝ) := by exact_mod_cast hY_ge
    have hK1_r : (1 : ℝ) ≤ (K_1 : ℝ) := by exact_mod_cast hK1
    linarith
  exact_mod_cast hlt_real

private lemma mix_VU_transfer {numH μ ϱ k : ℕ} {g : Fin (2 ^ μ) → ℝ}
    {f₁ f₂ : Fin numH → Fin (2 ^ μ) → ℕ} (hf : f₁ = f₂)
    (h :
      (∑ idx : Fin numH,
        ∑ y : Fin (2 ^ k),
          ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => f₁ idx x >>> (μ - k) = y.1), g x) -
            ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), g x) ^ 2) / (numH : ℝ) ≤
        (1 + (2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2 ∧
      (∑ idx : Fin numH,
        ∑ y : Fin (2 ^ k),
          ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => f₁ idx x >>> (μ - k) = y.1),
            ∑ x' ∈ (Finset.univ.filter (fun x' : Fin (2 ^ μ) => f₁ idx x' >>> (μ - k) = y.1)).erase x,
              g x * g x') / (numH : ℝ) ≤
        ((2 ^ k : ℝ)⁻¹) * (∑ x : Fin (2 ^ μ), g x) ^ 2 +
          ((2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2) :
    (∑ idx : Fin numH,
      ∑ y : Fin (2 ^ k),
        ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => f₂ idx x >>> (μ - k) = y.1), g x) -
          ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), g x) ^ 2) / (numH : ℝ) ≤
      (1 + (2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2 ∧
    (∑ idx : Fin numH,
      ∑ y : Fin (2 ^ k),
        ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => f₂ idx x >>> (μ - k) = y.1),
          ∑ x' ∈ (Finset.univ.filter (fun x' : Fin (2 ^ μ) => f₂ idx x' >>> (μ - k) = y.1)).erase x,
            g x * g x') / (numH : ℝ) ≤
      ((2 ^ k : ℝ)⁻¹) * (∑ x : Fin (2 ^ μ), g x) ^ 2 +
        ((2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2 := by
  subst hf; exact h

private lemma reset_prep_partA
    (H E μ ϱ Δ D_full B u S_scale numH s_c K_1 y W_det fExp : ℕ) (σ : ℝ)
    (hΔ : 1 ≤ Δ) (hϱ : 1 ≤ ϱ) (hϱμ : ϱ ≤ μ) (hΔD : Δ ≤ D_full)
    (hu_pos : 1 ≤ u) (huB : u ≤ B) (hS : 1 ≤ S_scale) (hnumH_ge : 1 ≤ numH)
    (hs_c : s_c = 64 * Nat.clog 2 (2 * Δ)) (hK1_eq : K_1 = Δ * 2 ^ (s_c / 2))
    (hY_ge : 16 * K_1 + 2 ≤ 2 ^ y)
    (hf_pos : 1 ≤ fExp) (hf_le : fExp ≤ ϱ)
    (hrpow_le : (W_det : ℝ) * (3 / ((2 ^ fExp : ℕ) : ℝ) + 368 * (((2 ^ fExp : ℕ) : ℝ) ^ (-(7 : ℝ) / 8)) +
      6 * ((K_1 : ℝ) ^ 2) / ((2 ^ fExp : ℕ) : ℝ)) ≤ 1)
    (hσ_cb : (((2 ^ fExp * H * 2 ^ μ : ℕ) : ℝ) * (B : ℝ)) / ((2 ^ ϱ : ℕ) : ℝ) ≤ σ)
    (isFrozen : Fin H → Bool) (src dst : Fin E → Fin H)
    (shift : Fin E → (Fin μ → Bool)) (width : Fin E → (Fin μ → Bool) → ℕ)
    (loadNat : Fin H → (Fin μ → Bool) → ℕ)
    (actInc : Fin H → Fin Δ → Option (Fin E × Bool))
    (tethInc : Fin H → Fin D_full → Option (Fin E × Bool))
    (θVal : Fin numH → ℕ → ℕ)
    (hθ_lt : ∀ (idx : Fin numH) (x : Fin (2 ^ μ)), θVal idx x.1 < 2 ^ μ)
    (hθ_xor : ∀ (idx : Fin numH) (x y : Fin (2 ^ μ)),
      θVal idx (x.1 ^^^ y.1) = θVal idx x.1 ^^^ θVal idx y.1)
    (hθ_bij : ∀ idx : Fin numH,
      Function.Bijective fun x : Fin (2 ^ μ) =>
        (⟨θVal idx x.1 % 2 ^ μ, Nat.mod_lt _ (Nat.two_pow_pos μ)⟩ : Fin (2 ^ μ)))
    (hθ_mix : ∀ (g : Fin (2 ^ μ) → ℝ) (k : ℕ), μ - ϱ ≤ k → k < μ →
      (∑ idx : Fin numH,
        ∑ y : Fin (2 ^ k),
          ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal idx x.1 >>> (μ - k) = y.1), g x) -
            ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), g x) ^ 2) / (numH : ℝ) ≤
        (1 + (2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2 ∧
      (∑ idx : Fin numH,
        ∑ y : Fin (2 ^ k),
          ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal idx x.1 >>> (μ - k) = y.1),
            ∑ x' ∈ (Finset.univ.filter (fun x' : Fin (2 ^ μ) => θVal idx x'.1 >>> (μ - k) = y.1)).erase x,
              g x * g x') / (numH : ℝ) ≤
        ((2 ^ k : ℝ)⁻¹) * (∑ x : Fin (2 ^ μ), g x) ^ 2 +
          ((2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2)
    (hnoFF : ∀ e : Fin E, ¬(isFrozen (src e) = true ∧ isFrozen (dst e) = true))
    (hactInc_iff : ∀ v : Fin H, isFrozen v = false →
      ∀ (e : Fin E) (isDst : Bool),
        ((!isFrozen (src e) && !isFrozen (dst e)) = true ∧ (if isDst then dst e = v else src e = v)) ↔
          ∃ idx : Fin Δ, actInc v idx = some (e, isDst))
    (hactInc_inj : ∀ v idx₁ idx₂ p, actInc v idx₁ = some p → actInc v idx₂ = some p → idx₁ = idx₂)
    (htethInc_iff : ∀ v : Fin H,
      ∀ (e : Fin E) (isDst : Bool),
        ((isFrozen (src e) != isFrozen (dst e)) = true ∧ (if isDst then dst e = v else src e = v)) ↔
          ∃ idx : Fin D_full, tethInc v idx = some (e, isDst))
    (hload_le : ∀ v x, loadNat v x ≤ S_scale * B)
    (hload_ge : ∀ v x, isFrozen v = false →
      S_scale * ((∑ e ∈ Finset.univ.filter (fun e => src e = v), width e x) +
                 (∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e (xorVec x (shift e)))) ≤
        loadNat v x) :
    let Y : ℕ := 2 ^ y
    let F : ℕ := 2 ^ fExp
    let r : ℕ := 2 ^ ϱ
    let s_teth : ℕ := 64 * Nat.clog 2 (4 * D_full)
    let isActEdge : Fin E → Bool := fun e => !isFrozen (src e) && !isFrozen (dst e)
    let isTether : Fin E → Bool := fun e => isFrozen (src e) != isFrozen (dst e)
    let stepOf : Fin E → ℕ := fun e => if isTether e then s_teth else s_c
    let M_real : ℝ :=
      (∑ v : Fin H, ∑ x : Fin μ → Bool, (loadNat v x : ℝ)) / (S_scale : ℝ)
    let baseExpInitNat (v : Fin H) : ℕ :=
      let sumL := ∑ x : Fin (2 ^ μ), loadNat v (natToBits x.1)
      ((List.range (ϱ + 1)).reverse.find? fun e =>
        decide (fExp ≤ e ∧ 2 ^ e * sumL ≤ F * S_scale * B * 2 ^ μ)).getD fExp
    let baseExpStepNat (eCur : Fin H → ℕ) (v : Fin H) : ℕ :=
      let s1 := (Finset.univ.filter fun e : Fin E => src e = v).fold min (eCur v)
        (fun e => eCur (dst e) + stepOf e / 2)
      (Finset.univ.filter fun e : Fin E => dst e = v).fold min s1
        (fun e => eCur (src e) + stepOf e / 2)
    let eV : Fin H → ℕ := Nat.iterate baseExpStepNat (ϱ + 1) baseExpInitNat
    let sV (v : Fin H) : ℕ := 2 ^ eV v
    let jV (v : Fin H) : ℕ := ϱ - eV v
    let subLoadNat (idx : Fin numH) (v : Fin H) (j p : ℕ) : ℕ :=
      ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal idx x.1 >>> (ϱ - j) = p),
        loadNat v (natToBits x.1)
    let baseMarkTableNat (idx : Fin numH) : ℕ → ℕ → Fin H → ℕ → Bool :=
      Nat.rec
        (fun _ v p => decide (subLoadNat idx v ϱ p > 2 * F * S_scale * B))
        (fun rem prev r' v p =>
          if r' ≤ rem then prev r' v p
          else
            let j := ϱ - (rem + 1)
            decide (subLoadNat idx v j p > 2 * F * S_scale * B) ||
            prev rem v (2 * p) || prev rem v (2 * p + 1) ||
            (List.finRange E).any fun e =>
              let s := stepOf e
              if 1 ≤ s ∧ s ≤ rem + 1 then
                let τs := θVal idx (bitsToNat (shift e)) >>> (ϱ - (j + s))
                (List.range (2 ^ s)).any fun q =>
                  let p' := ((p <<< s) ^^^ q) ^^^ τs
                  (decide (src e = v) && prev (rem + 1 - s) (dst e) p') ||
                  (decide (dst e = v) && prev (rem + 1 - s) (src e) p')
              else false)
    let baseMarkNat (idx : Fin numH) (v : Fin H) (j p : ℕ) : Bool :=
      baseMarkTableNat idx ϱ (ϱ - j) v p
    let jUnm (idx : Fin numH) (v : Fin H) (x : Fin μ → Bool) : ℕ :=
      ((List.range (ϱ + 1)).find? fun j =>
        decide (jV v ≤ j) && !baseMarkNat idx v j (θVal idx (bitsToNat x) >>> (ϱ - j))).getD ϱ
    let eMinEdge (e : Fin E) : ℕ := min (eV (src e)) (eV (dst e))
    let sumWEdge (e : Fin E) : ℕ :=
      ∑ x : Fin (2 ^ μ), if isActEdge e then width e (natToBits x.1) else 0
    let numCap (e : Fin E) : ℕ :=
      sumWEdge e * K_1 + 2 ^ (μ - eMinEdge e) * F * B
    let denCap (e : Fin E) : ℕ :=
      2 ^ (μ - eMinEdge e) * K_1
    let qOfEdge (e : Fin E) : ℕ :=
      (numCap e * Y + denCap e * (8 * F * B) - 1) / (denCap e * (8 * F * B))
    let contactLoadNat (idx : Fin numH) (e : Fin E) (c : ℕ) : ℕ :=
      ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal idx x.1 >>> eMinEdge e = c),
        if isActEdge e then width e (natToBits x.1) else 0
    let contactOverNat (idx : Fin numH) (e : Fin E) (c : ℕ) : Bool :=
      decide (contactLoadNat idx e c * denCap e > numCap e)
    let isBadNat (idx : Fin numH) (v : Fin H) (p : ℕ) : Bool :=
      baseMarkNat idx v (jV v) p ||
      (!isFrozen v &&
        (List.finRange Δ).any fun aIdx =>
          Option.elim (actInc v aIdx) false fun pr =>
            let e := pr.1; let isDst := pr.2
            let d := eV v - eMinEdge e
            let τc := θVal idx (bitsToNat (shift e)) >>> eMinEdge e
            (List.range (2 ^ d)).any fun subC =>
              let c := if isDst then ((p <<< d) ^^^ subC) ^^^ τc else (p <<< d) ^^^ subC
              contactOverNat idx e c)
    let badLoadNat (idx : Fin numH) : ℕ :=
      ∑ v : Fin H, ∑ p : Fin (2 ^ (μ - eV v)),
        if isBadNat idx v p.1 then subLoadNat idx v (jV v) p.1 else 0
    let contactOff (v : Fin H) (aIdx : Fin Δ) (subC : ℕ) : ℕ :=
      (∑ a' ∈ Finset.univ.filter (fun a' : Fin Δ => a'.1 < aIdx.1),
        Option.elim (actInc v a') 0 fun pr =>
          2 ^ (eV v - eMinEdge pr.1) * qOfEdge pr.1) +
      Option.elim (actInc v aIdx) 0 fun pr => subC * qOfEdge pr.1
    ((∀ v, fExp ≤ eV v ∧ eV v ≤ ϱ) ∧
     (∀ e, eV (src e) ≤ eV (dst e) + stepOf e / 2 ∧
           eV (dst e) ≤ eV (src e) + stepOf e / 2) ∧
     (∑ v : Fin H, (2 ^ μ : ℝ) / (sV v : ℝ)) ≤
       (2 * σ + 4 * M_real) / ((F : ℝ) * (B : ℝ))) ∧
    ((∀ idx v x,
       jV v ≤ jUnm idx v x ∧ jUnm idx v x ≤ ϱ ∧
       baseMarkNat idx v (jUnm idx v x) (θVal idx (bitsToNat x) >>> (ϱ - jUnm idx v x)) = false ∧
       subLoadNat idx v (jUnm idx v x) (θVal idx (bitsToNat x) >>> (ϱ - jUnm idx v x)) ≤
         2 * F * S_scale * B) ∧
     (∀ idx v x, isBadNat idx v (θVal idx (bitsToNat x) >>> eV v) = false →
       jUnm idx v x = jV v) ∧
     (∀ idx e x,
       let j₁ := jUnm idx (src e) x
       let j₂ := jUnm idx (dst e) (xorVec x (shift e))
       let p₁ := (θVal idx (bitsToNat x) >>> (ϱ - j₁)) % 2 ^ j₁
       let p₂ := (θVal idx (bitsToNat (xorVec x (shift e))) >>> (ϱ - j₂)) % 2 ^ j₂
       let τ_lo := θVal idx (bitsToNat (shift e)) % r
       j₁ ≤ j₂ + stepOf e ∧ j₂ ≤ j₁ + stepOf e ∧
       relCodeOf ϱ (stepOf e) j₁ j₂ p₂ τ_lo < K_rc (stepOf e) ∧
       applyRelCode ϱ (stepOf e) j₁ p₁ τ_lo (relCodeOf ϱ (stepOf e) j₁ j₂ p₂ τ_lo) = some (j₂, p₂) ∧
       relCodeOf ϱ (stepOf e) j₂ j₁ p₁ τ_lo < K_rc (stepOf e) ∧
       applyRelCode ϱ (stepOf e) j₂ p₂ τ_lo (relCodeOf ϱ (stepOf e) j₂ j₁ p₁ τ_lo) = some (j₁, p₁))) ∧
    ((∀ e, 1 ≤ qOfEdge e) ∧
     (∀ v, isFrozen v = false →
       (∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) 0 fun pr =>
         2 ^ (eV v - eMinEdge pr.1) * qOfEdge pr.1) < Y / 2) ∧
     (∀ v a₁ a₂ pr₁ pr₂ s₁ s₂,
       isFrozen v = false →
       actInc v a₁ = some pr₁ → actInc v a₂ = some pr₂ →
       s₁ < 2 ^ (eV v - eMinEdge pr₁.1) → s₂ < 2 ^ (eV v - eMinEdge pr₂.1) →
       (a₁ ≠ a₂ ∨ s₁ ≠ s₂) →
       ∀ t₁ t₂, t₁ < qOfEdge pr₁.1 → t₂ < qOfEdge pr₂.1 →
         contactOff v a₁ s₁ + t₁ ≠ contactOff v a₂ s₂ + t₂)) ∧
    ((W_det : ℝ) *
      ((∑ idx : Fin numH, (badLoadNat idx : ℝ) / (S_scale : ℝ)) / (numH : ℝ)) ≤
      M_real + σ) ∧
    (∀ idx v (p : Fin (2 ^ (μ - eV v))),
      isBadNat idx v p.1 = false →
      ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal idx x.1 >>> eV v = p.1),
        loadNat v (natToBits x.1) ≤ 2 * F * S_scale * B) ∧
    (∀ idx v x aIdx pr,
      isFrozen v = false →
      isBadNat idx v (θVal idx (bitsToNat x) >>> eV v) = false →
      actInc v aIdx = some pr →
      let xSrc := if pr.2 then xorVec x (shift pr.1) else x
      contactOverNat idx pr.1 (θVal idx (bitsToNat xSrc) >>> eMinEdge pr.1) = false) := by
  intro Y F r s_teth isActEdge isTether stepOf M_real
    baseExpInitNat baseExpStepNat eV sV jV subLoadNat baseMarkTableNat baseMarkNat jUnm
    eMinEdge sumWEdge numCap denCap qOfEdge contactLoadNat contactOverNat isBadNat badLoadNat
    contactOff
  have hB_pos : 1 ≤ B := le_trans hu_pos huB
  have hK1_pos : 1 ≤ K_1 := by rw [hK1_eq]; exact Nat.mul_pos hΔ (Nat.two_pow_pos _)
  have hF_pos : 1 ≤ F := Nat.one_le_two_pow
  have hθ_inj : ∀ idx : Fin numH, Function.Injective fun x : Fin (2 ^ μ) => θVal idx x.1 := by
    intro idx x₁ x₂ h
    dsimp only at h
    exact (hθ_bij idx).1 (show (⟨θVal idx x₁.1 % 2 ^ μ, _⟩ : Fin (2 ^ μ)) =
      ⟨θVal idx x₂.1 % 2 ^ μ, _⟩ from Fin.ext (by dsimp only; rw [h]))
  let outWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
    ∑ e ∈ Finset.univ.filter (fun e => src e = v), width e x
  let inWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
    ∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e (xorVec x (shift e))
  -- 2. Apply `halving_colonies_and_bases` Part (4) with `D_full' = 2 * D_full`
  have hdeg := active_deg_and_full_deg hΔD isFrozen src dst actInc tethInc
    hnoFF hactInc_iff htethInc_iff
  let θPerm : Fin numH → Equiv.Perm (Fin (2 ^ μ)) := fun idx =>
    Equiv.ofBijective
      (fun x : Fin (2 ^ μ) => ⟨θVal idx x.1, hθ_lt idx x⟩)
      (by
        have hb := hθ_bij idx
        have hfun : (fun x : Fin (2 ^ μ) => (⟨θVal idx x.1, hθ_lt idx x⟩ : Fin (2 ^ μ))) =
            (fun x : Fin (2 ^ μ) => (⟨θVal idx x.1 % 2 ^ μ, Nat.mod_lt _ (Nat.two_pow_pos μ)⟩ : Fin (2 ^ μ))) := by
          funext x; exact Fin.ext (Nat.mod_eq_of_lt (hθ_lt idx x)).symm
        rw [hfun]; exact hb)
  have hθPerm_val : ∀ (idx : Fin numH) (x : Fin (2 ^ μ)), (θPerm idx x).1 = θVal idx x.1 :=
    fun _ _ => rfl
  let shiftFin : Fin E → Fin (2 ^ μ) := fun e => ⟨bitsToNat (shift e), bitsToNat_lt _⟩
  let loadR : Fin H → Fin (2 ^ μ) → ℝ := fun v x => (loadNat v (natToBits x.1) : ℝ) / (S_scale : ℝ)
  let edgeWR : Fin E → Fin (2 ^ μ) → ℝ := fun e x =>
    if isActEdge e then (width e (natToBits x.1) : ℝ) else 0
  have hSpos : (0 : ℝ) < (S_scale : ℝ) := by positivity
  have hloadR_bounds : ∀ v x, 0 ≤ loadR v x ∧ loadR v x ≤ (B : ℝ) := fun v x => by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hSpos), (div_le_iff₀ hSpos).mpr ?_⟩
    have h' : ((loadNat v (natToBits x.1) : ℕ) : ℝ) ≤ ((S_scale * B : ℕ) : ℝ) := by
      exact_mod_cast hload_le v (natToBits x.1)
    push_cast at h' ⊢; linarith
  have hedgeWR_bounds : ∀ e x, 0 ≤ edgeWR e x ∧ edgeWR e x ≤ (B : ℝ) := fun e x => by
    dsimp only [edgeWR]
    split_ifs with ha
    · refine ⟨Nat.cast_nonneg _, ?_⟩
      have hfr : isFrozen (src e) = false := by
        dsimp only [isActEdge] at ha; simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha; exact ha.1
      have hw_le_out : width e (natToBits x.1) ≤ outWidth (src e) (natToBits x.1) :=
        Finset.single_le_sum (f := fun e' => width e' (natToBits x.1)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      have h1 : S_scale * width e (natToBits x.1) ≤ S_scale * B :=
        le_trans (Nat.mul_le_mul_left S_scale (le_trans hw_le_out (Nat.le_add_right _ _)))
          (le_trans (hload_ge (src e) (natToBits x.1) hfr) (hload_le (src e) (natToBits x.1)))
      have h2 := Nat.le_of_mul_le_mul_left h1 (by omega : 0 < S_scale)
      exact_mod_cast h2
    · exact ⟨le_rfl, Nat.cast_nonneg B⟩
  have hdeg_load : ∀ v x,
      (∑ e ∈ Finset.univ.filter (fun e => isTether e = false ∧ src e = v), edgeWR e x) +
      (∑ e ∈ Finset.univ.filter (fun e => isTether e = false ∧ dst e = v),
        edgeWR e ⟨x.1 ^^^ (shiftFin e).1, Nat.xor_lt_two_pow x.2 (shiftFin e).2⟩) ≤ loadR v x := by
    intro v x
    by_cases hfr : isFrozen v = true
    · have h0 : ∀ e, isTether e = false ∧ src e = v → edgeWR e x = 0 := by
        intro e ⟨_, hs⟩
        have hactf : isActEdge e = false := by dsimp only [isActEdge]; rw [hs, hfr]; rfl
        dsimp only [edgeWR]; rw [hactf]; simp
      have h1 : ∀ e, isTether e = false ∧ dst e = v →
          edgeWR e ⟨x.1 ^^^ (shiftFin e).1, Nat.xor_lt_two_pow x.2 (shiftFin e).2⟩ = 0 := by
        intro e ⟨_, hd⟩
        have hactf : isActEdge e = false := by dsimp only [isActEdge]; rw [hd, hfr]; simp
        dsimp only [edgeWR]; rw [hactf]; simp
      rw [Finset.sum_eq_zero fun e he => h0 e (Finset.mem_filter.mp he).2,
          Finset.sum_eq_zero fun e he => h1 e (Finset.mem_filter.mp he).2, add_zero]
      exact (hloadR_bounds v x).1
    · have hv : isFrozen v = false := Bool.eq_false_iff.mpr hfr
      have hle1 : (∑ e ∈ Finset.univ.filter (fun e => isTether e = false ∧ src e = v), edgeWR e x) ≤
          (outWidth v (natToBits x.1) : ℝ) := by
        dsimp only [outWidth]; push_cast
        refine le_trans (Finset.sum_le_sum fun e _ => ?_)
          (Finset.sum_le_sum_of_subset_of_nonneg (fun e he => by
            rw [Finset.mem_filter] at he ⊢; exact ⟨Finset.mem_univ _, he.2.2⟩)
            (fun _ _ _ => Nat.cast_nonneg _))
        dsimp only [edgeWR]; split_ifs <;> [exact le_rfl; exact Nat.cast_nonneg _]
      have hle2 : (∑ e ∈ Finset.univ.filter (fun e => isTether e = false ∧ dst e = v),
          edgeWR e ⟨x.1 ^^^ (shiftFin e).1, Nat.xor_lt_two_pow x.2 (shiftFin e).2⟩) ≤
          (inWidth v (natToBits x.1) : ℝ) := by
        dsimp only [inWidth]; push_cast
        refine le_trans (Finset.sum_le_sum fun e _ => ?_)
          (Finset.sum_le_sum_of_subset_of_nonneg (fun e he => by
            rw [Finset.mem_filter] at he ⊢; exact ⟨Finset.mem_univ _, he.2.2⟩)
            (fun _ _ _ => Nat.cast_nonneg _))
        have hx_eq : natToBits (n := μ) (x.1 ^^^ (shiftFin e).1) = xorVec (natToBits x.1) (shift e) := by
          have hb : bitsToNat (xorVec (natToBits (n := μ) x.1) (shift e)) = x.1 ^^^ (shiftFin e).1 := by
            rw [bitsToNat_xorVec, bitsToNat_natToBits x.2]
          exact (congrArg (natToBits (n := μ)) hb.symm).trans (natToBits_bitsToNat _)
        dsimp only [edgeWR]; rw [hx_eq]; split_ifs <;> [exact le_rfl; exact Nat.cast_nonneg _]
      have hlg : (outWidth v (natToBits x.1) : ℝ) + (inWidth v (natToBits x.1) : ℝ) ≤ loadR v x := by
        dsimp only [loadR]; rw [le_div_iff₀ hSpos]
        have h' : ((S_scale * (outWidth v (natToBits x.1) + inWidth v (natToBits x.1)) : ℕ) : ℝ) ≤
            (loadNat v (natToBits x.1) : ℝ) := Nat.cast_le.mpr (hload_ge v (natToBits x.1) hv)
        rw [Nat.cast_mul, Nat.cast_add, mul_comm] at h'; exact h'
      exact le_trans (add_le_add hle1 hle2) hlg
  have hcb4 := SimpleOmega94.halving_colonies_and_bases.2.2.2.2.2
    (H := H) (E := E) (μ := μ) (ϱ := ϱ) (Δ := Δ) (D_full := 2 * D_full)
    (fExp := fExp) (K₁ := K_1) (numH := numH)
    hϱ hϱμ hΔ (by omega) hf_pos hf_le
    (by dsimp only; rw [if_neg Bool.false_ne_true, ← hs_c, ← hK1_eq]) hK1_pos hnumH_ge
    src dst isTether shiftFin loadR edgeWR (B : ℝ) σ (by positivity)
    hloadR_bounds hedgeWR_bounds hdeg_load hdeg.1 hdeg.2 hσ_cb
    θPerm
    (fun idx x y => hθ_xor idx x y)
    hθ_mix
  -- Show our pure-ℕ `eV`, `baseMarkNat`, `isBadNat`, `badLoadNat`, `M_real` match `hcb4`
  have heV_eq : eV = Nat.iterate (fun eCur v =>
      let s1 := (Finset.univ.filter fun e : Fin E => src e = v).fold min (eCur v)
        (fun e => eCur (dst e) + (if isTether e then 64 * Nat.clog 2 (2 * (2 * D_full)) else 64 * Nat.clog 2 (2 * Δ)) / 2)
      (Finset.univ.filter fun e : Fin E => dst e = v).fold min s1
        (fun e => eCur (src e) + (if isTether e then 64 * Nat.clog 2 (2 * (2 * D_full)) else 64 * Nat.clog 2 (2 * Δ)) / 2))
      (ϱ + 1)
      (fun v => ((List.range (ϱ + 1)).reverse.find? fun e =>
        decide (fExp ≤ e ∧ ((2 ^ e : ℕ) : ℝ) * ((∑ x : Fin (2 ^ μ), loadR v x) / (2 ^ μ : ℝ)) ≤
          ((2 ^ fExp : ℕ) : ℝ) * (B : ℝ))).getD fExp) := by
    have hstep_eq : baseExpStepNat = fun eCur v =>
        let s1 := (Finset.univ.filter fun e : Fin E => src e = v).fold min (eCur v)
          (fun e => eCur (dst e) + (if isTether e then 64 * Nat.clog 2 (2 * (2 * D_full)) else 64 * Nat.clog 2 (2 * Δ)) / 2)
        (Finset.univ.filter fun e : Fin E => dst e = v).fold min s1
          (fun e => eCur (src e) + (if isTether e then 64 * Nat.clog 2 (2 * (2 * D_full)) else 64 * Nat.clog 2 (2 * Δ)) / 2) := by
      funext eCur v
      have h4 : 4 * D_full = 2 * (2 * D_full) := by ring
      dsimp only [baseExpStepNat, stepOf, s_teth]; rw [h4, hs_c]
    have hinit_eq : baseExpInitNat = fun v =>
        ((List.range (ϱ + 1)).reverse.find? fun e =>
          decide (fExp ≤ e ∧ ((2 ^ e : ℕ) : ℝ) * ((∑ x : Fin (2 ^ μ), loadR v x) / (2 ^ μ : ℝ)) ≤
            ((2 ^ fExp : ℕ) : ℝ) * (B : ℝ))).getD fExp := by
      funext v; exact baseExpInitNat_eq_real hS loadNat v
    dsimp only [eV]; rw [hstep_eq, hinit_eq]
  have hM_eq : M_real = ∑ v : Fin H, ∑ x : Fin (2 ^ μ), loadR v x := by
    dsimp only [M_real, loadR]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [bitsToNat_equiv_sum, Finset.sum_div]
  have heV_bounds : ∀ v, fExp ≤ eV v ∧ eV v ≤ ϱ := by
    have h := hcb4.1; dsimp only at h; rw [heV_eq]; exact h
  have heV_smooth : ∀ e, eV (src e) ≤ eV (dst e) + stepOf e / 2 ∧
      eV (dst e) ≤ eV (src e) + stepOf e / 2 := by
    have h4 : 4 * D_full = 2 * (2 * D_full) := by ring
    intro e
    have h := hcb4.2.1 e; dsimp only at h
    rw [← heV_eq] at h
    dsimp only [stepOf, s_teth]; rw [hs_c, h4]; exact h
  have hbase_cnt : (∑ v : Fin H, (2 ^ μ : ℝ) / (sV v : ℝ)) ≤
      (2 * σ + 4 * M_real) / ((F : ℝ) * (B : ℝ)) := by
    have h := hcb4.2.2.1; dsimp only at h
    rw [← heV_eq, ← hM_eq] at h
    exact h
  have hcap_sum := hcb4.2.2.2.1
  dsimp only at hcap_sum
  rw [← heV_eq] at hcap_sum
  have hbm_eq : ∀ (idx : Fin numH) (v : Fin H) (j p : ℕ),
      baseMarkNat idx v j p =
        (Nat.rec
          (fun _ v p => decide ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
              (θPerm idx x).1 >>> (ϱ - ϱ) = p), loadR v x) > 2 * (F : ℝ) * (B : ℝ)))
          (fun rem prev r' v p =>
            if r' ≤ rem then prev r' v p
            else
              let j := ϱ - (rem + 1)
              decide ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
                (θPerm idx x).1 >>> (ϱ - j) = p), loadR v x) > 2 * (F : ℝ) * (B : ℝ)) ||
              prev rem v (2 * p) || prev rem v (2 * p + 1) ||
              (List.finRange E).any fun e =>
                let s := if isTether e then 64 * Nat.clog 2 (2 * (2 * D_full)) else 64 * Nat.clog 2 (2 * Δ)
                if 1 ≤ s ∧ s ≤ rem + 1 then
                  let τs := (θPerm idx (shiftFin e)).1 >>> (ϱ - (j + s))
                  (List.range (2 ^ s)).any fun q =>
                    let p' := ((p <<< s) ^^^ q) ^^^ τs
                    (decide (src e = v) && prev (rem + 1 - s) (dst e) p') ||
                    (decide (dst e = v) && prev (rem + 1 - s) (src e) p')
                else false) ϱ (ϱ - j) v p) := by
    intro idx v j p
    have h4 : 4 * D_full = 2 * (2 * D_full) := by ring
    have hstep_eq : stepOf = fun e =>
        if isTether e then 64 * Nat.clog 2 (2 * (2 * D_full)) else 64 * Nat.clog 2 (2 * Δ) := by
      funext e; dsimp only [stepOf, s_teth]; rw [h4, hs_c]
    have h1 := baseMarkTableNat_eq_real (ϱ := ϱ) (F := F) (B := B) hS src dst shift stepOf
      (θVal idx) (hθ_lt idx) loadNat ϱ (ϱ - j) v p
    refine h1.trans ?_
    dsimp only [θPerm, shiftFin, loadR]
    have hsubst_step : ∀ (f g : Fin E → ℕ), f = g →
        (Nat.rec (motive := fun _ => ℕ → Fin H → ℕ → Bool)
          (fun _ v p => decide ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
              (⟨θVal idx x.1, hθ_lt idx x⟩ : Fin (2 ^ μ)).1 >>> (ϱ - ϱ) = p),
              (loadNat v (natToBits x.1) : ℝ) / (S_scale : ℝ)) > 2 * (F : ℝ) * (B : ℝ)))
          (fun rem prev r' v p =>
            if r' ≤ rem then prev r' v p
            else
              let j := ϱ - (rem + 1)
              decide ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
                (⟨θVal idx x.1, hθ_lt idx x⟩ : Fin (2 ^ μ)).1 >>> (ϱ - j) = p),
                (loadNat v (natToBits x.1) : ℝ) / (S_scale : ℝ)) > 2 * (F : ℝ) * (B : ℝ)) ||
              prev rem v (2 * p) || prev rem v (2 * p + 1) ||
              (List.finRange E).any fun e =>
                let s := f e
                if 1 ≤ s ∧ s ≤ rem + 1 then
                  let τs := (⟨θVal idx (bitsToNat (shift e)), hθ_lt idx ⟨bitsToNat (shift e), bitsToNat_lt _⟩⟩ : Fin (2 ^ μ)).1 >>> (ϱ - (j + s))
                  (List.range (2 ^ s)).any fun q =>
                    let p' := ((p <<< s) ^^^ q) ^^^ τs
                    (decide (src e = v) && prev (rem + 1 - s) (dst e) p') ||
                    (decide (dst e = v) && prev (rem + 1 - s) (src e) p')
                else false) ϱ (ϱ - j) v p) =
        (Nat.rec (motive := fun _ => ℕ → Fin H → ℕ → Bool)
          (fun _ v p => decide ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
              (⟨θVal idx x.1, hθ_lt idx x⟩ : Fin (2 ^ μ)).1 >>> (ϱ - ϱ) = p),
              (loadNat v (natToBits x.1) : ℝ) / (S_scale : ℝ)) > 2 * (F : ℝ) * (B : ℝ)))
          (fun rem prev r' v p =>
            if r' ≤ rem then prev r' v p
            else
              let j := ϱ - (rem + 1)
              decide ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
                (⟨θVal idx x.1, hθ_lt idx x⟩ : Fin (2 ^ μ)).1 >>> (ϱ - j) = p),
                (loadNat v (natToBits x.1) : ℝ) / (S_scale : ℝ)) > 2 * (F : ℝ) * (B : ℝ)) ||
              prev rem v (2 * p) || prev rem v (2 * p + 1) ||
              (List.finRange E).any fun e =>
                let s := g e
                if 1 ≤ s ∧ s ≤ rem + 1 then
                  let τs := (⟨θVal idx (bitsToNat (shift e)), hθ_lt idx ⟨bitsToNat (shift e), bitsToNat_lt _⟩⟩ : Fin (2 ^ μ)).1 >>> (ϱ - (j + s))
                  (List.range (2 ^ s)).any fun q =>
                    let p' := ((p <<< s) ^^^ q) ^^^ τs
                    (decide (src e = v) && prev (rem + 1 - s) (dst e) p') ||
                    (decide (dst e = v) && prev (rem + 1 - s) (src e) p')
                else false) ϱ (ϱ - j) v p) := fun f g hfg => by subst hfg; rfl
    exact hsubst_step stepOf _ hstep_eq
  -- 3. Unmarked depth `jUnm` bounds & universal smoothness
  have hstep_pos : ∀ e, 1 ≤ stepOf e := fun e => by
    dsimp only [stepOf, s_teth]; rw [hs_c]
    have h1 : 1 ≤ Nat.clog 2 (4 * D_full) := Nat.clog_pos (by omega) (by omega)
    have h2 : 1 ≤ Nat.clog 2 (2 * Δ) := Nat.clog_pos (by omega) (by omega)
    split_ifs <;> omega
  have hjUnm_all : ∀ idx : Fin numH,
      (∀ v x, jV v ≤ jUnm idx v x ∧ jUnm idx v x ≤ ϱ ∧
        baseMarkNat idx v (jUnm idx v x) (θVal idx (bitsToNat x) >>> (ϱ - jUnm idx v x)) = false ∧
        subLoadNat idx v (jUnm idx v x) (θVal idx (bitsToNat x) >>> (ϱ - jUnm idx v x)) ≤ 2 * F * S_scale * B) ∧
      (∀ v x, isBadNat idx v (θVal idx (bitsToNat x) >>> eV v) = false → jUnm idx v x = jV v) ∧
      (∀ e x,
        let j₁ := jUnm idx (src e) x
        let j₂ := jUnm idx (dst e) (xorVec x (shift e))
        let p₁ := (θVal idx (bitsToNat x) >>> (ϱ - j₁)) % 2 ^ j₁
        let p₂ := (θVal idx (bitsToNat (xorVec x (shift e))) >>> (ϱ - j₂)) % 2 ^ j₂
        let τ_lo := θVal idx (bitsToNat (shift e)) % r
        j₁ ≤ j₂ + stepOf e ∧ j₂ ≤ j₁ + stepOf e ∧
        relCodeOf ϱ (stepOf e) j₁ j₂ p₂ τ_lo < K_rc (stepOf e) ∧
        applyRelCode ϱ (stepOf e) j₁ p₁ τ_lo (relCodeOf ϱ (stepOf e) j₁ j₂ p₂ τ_lo) = some (j₂, p₂) ∧
        relCodeOf ϱ (stepOf e) j₂ j₁ p₁ τ_lo < K_rc (stepOf e) ∧
        applyRelCode ϱ (stepOf e) j₂ p₂ τ_lo (relCodeOf ϱ (stepOf e) j₂ j₁ p₁ τ_lo) = some (j₁, p₁)) := by
    intro idx
    have hj := jUnm_props hF_pos hϱμ src dst shift stepOf hstep_pos
      (θVal idx) (hθ_lt idx) (hθ_xor idx) (hθ_inj idx) loadNat hload_le eV
      (fun v => (heV_bounds v).2) heV_smooth
    refine ⟨fun v x => ⟨(hj.1 v x).1, (hj.1 v x).2.1, (hj.1 v x).2.2.1, (hj.1 v x).2.2.2.1⟩,
      fun v x hnb => ?_, hj.2.2⟩
    have hbm : baseMarkNat idx v (jV v) (θVal idx (bitsToNat x) >>> eV v) = false := by
      dsimp only [isBadNat] at hnb
      rw [Bool.or_eq_false_iff] at hnb
      exact hnb.1
    exact hj.2.1 v x hbm
  -- 4. Contact intervals
  have hq_props := qOfEdge_sum_lt_half hK1_pos hF_pos hB_pos hY_ge
    isFrozen src dst actInc hnoFF hactInc_iff hactInc_inj eV
    (fun v => le_trans (heV_bounds v).2 hϱμ) s_c hK1_eq
    (fun e ha => by
      have ht : isTether e = false := by
        dsimp only [isTether]
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha; rw [ha.1, ha.2]; rfl
      have hs := heV_smooth e; dsimp only [stepOf] at hs; rw [ht] at hs; exact hs)
    width hcap_sum
  have hci := contact_intervals_props eV src dst actInc qOfEdge
  have hgood_subLoad : ∀ idx v (p : Fin (2 ^ (μ - eV v))),
      isBadNat idx v p.1 = false →
      ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal idx x.1 >>> eV v = p.1),
        loadNat v (natToBits x.1) ≤ 2 * F * S_scale * B := by
    intro idx v p hnb
    have hbm : baseMarkNat idx v (jV v) p.1 = false := by
      dsimp only [isBadNat] at hnb; exact (Bool.or_eq_false_iff.mp hnb).1
    have hst := baseMarkTableNat_self (ϱ := ϱ) (F := F) (S_scale := S_scale) (B := B)
      src dst shift stepOf (θVal idx) loadNat
    have hld := hst.2.1 (ϱ - jV v) v p.1 (Nat.sub_le ϱ _) hbm
    dsimp only at hld
    rw [Nat.sub_sub_self (Nat.sub_le ϱ _), Nat.sub_sub_self (heV_bounds v).2] at hld
    exact hld
  have hgood_co : ∀ idx v x aIdx pr,
      isFrozen v = false →
      isBadNat idx v (θVal idx (bitsToNat x) >>> eV v) = false →
      actInc v aIdx = some pr →
      let xSrc := if pr.2 then xorVec x (shift pr.1) else x
      contactOverNat idx pr.1 (θVal idx (bitsToNat xSrc) >>> eMinEdge pr.1) = false := by
    intro idx v x aIdx pr hv hnb ha xSrc
    have hact_end := (hactInc_iff v hv pr.1 pr.2).mpr ⟨aIdx, ha⟩
    set d := eV v - eMinEdge pr.1
    set subC := (θVal idx (bitsToNat x) >>> eMinEdge pr.1) % 2 ^ d
    set c := θVal idx (bitsToNat xSrc) >>> eMinEdge pr.1
    dsimp only [isBadNat] at hnb
    rw [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false'] at hnb
    have h2 := hnb.2.resolve_left (by rw [hv]; decide)
    rw [List.any_eq_false] at h2
    have h3 := h2 aIdx (List.mem_finRange aIdx)
    rw [ha] at h3; dsimp only [Option.elim] at h3
    rw [Bool.not_eq_true, List.any_eq_false] at h3
    have hsubC_lt : subC < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
    have h4 := h3 subC (List.mem_range.mpr hsubC_lt)
    rw [Bool.not_eq_true] at h4
    have hd_le : eMinEdge pr.1 ≤ eV v := by
      dsimp only [eMinEdge]
      cases h2' : pr.2
      · rw [h2'] at hact_end; simp only [Bool.false_eq_true, ↓reduceIte] at hact_end
        rw [hact_end.2]; exact min_le_left _ _
      · rw [h2'] at hact_end; simp only [↓reduceIte] at hact_end
        rw [hact_end.2]; exact min_le_right _ _
    have hc_eq : (if pr.2 then
          (((θVal idx (bitsToNat x) >>> eV v) <<< d) ^^^ subC) ^^^ (θVal idx (bitsToNat (shift pr.1)) >>> eMinEdge pr.1)
        else ((θVal idx (bitsToNat x) >>> eV v) <<< d) ^^^ subC) = c := by
      have hdecomp : ((θVal idx (bitsToNat x) >>> eV v) <<< d) ^^^ subC =
          θVal idx (bitsToNat x) >>> eMinEdge pr.1 := by
        apply Nat.eq_of_testBit_eq; intro k
        simp only [subC, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
          Nat.testBit_shiftRight]
        by_cases hk : k < d
        · have hnd : ¬(d ≤ k) := by omega
          simp [hk, hnd]
        · have hdk : d ≤ k := by omega
          have hidx : eV v + (k - d) = eMinEdge pr.1 + k := by dsimp only [d]; omega
          simp [hk, hdk, hidx]
      rw [hdecomp]
      dsimp only [c, xSrc]
      cases pr.2
      · rfl
      · simp only [↓reduceIte]
        have hx := hθ_xor idx ⟨bitsToNat x, bitsToNat_lt _⟩ ⟨bitsToNat (shift pr.1), bitsToNat_lt _⟩
        dsimp only at hx
        rw [bitsToNat_xorVec, hx, shiftRight_xor_eq]
    rw [hc_eq] at h4; exact h4
  -- 8. Expected bad-base detour load bound
  have hbad_exp : (W_det : ℝ) *
      ((∑ idx : Fin numH, (badLoadNat idx : ℝ) / (S_scale : ℝ)) / (numH : ℝ)) ≤
      M_real + σ := by
    have hcb_exp_raw := hcb4.2.2.2.2.2
    dsimp only at hcb_exp_raw
    have hcb_exp :
        (∑ idx : Fin numH,
          ∑ v : Fin H, ∑ p : Fin (2 ^ (μ - eV v)),
            @ite ℝ
              ((Nat.rec
                (fun _ v p => decide ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
                    (θPerm idx x).1 >>> (ϱ - ϱ) = p), loadR v x) > 2 * (F : ℝ) * (B : ℝ)))
                (fun rem prev r' v p =>
                  if r' ≤ rem then prev r' v p
                  else
                    let j := ϱ - (rem + 1)
                    decide ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
                      (θPerm idx x).1 >>> (ϱ - j) = p), loadR v x) > 2 * (F : ℝ) * (B : ℝ)) ||
                    prev rem v (2 * p) || prev rem v (2 * p + 1) ||
                    (List.finRange E).any fun e =>
                      let s := if isTether e then 64 * Nat.clog 2 (2 * (2 * D_full)) else 64 * Nat.clog 2 (2 * Δ)
                      if 1 ≤ s ∧ s ≤ rem + 1 then
                        let τs := (θPerm idx (shiftFin e)).1 >>> (ϱ - (j + s))
                        (List.range (2 ^ s)).any fun q =>
                          let p' := ((p <<< s) ^^^ q) ^^^ τs
                          (decide (src e = v) && prev (rem + 1 - s) (dst e) p') ||
                          (decide (dst e = v) && prev (rem + 1 - s) (src e) p')
                      else false) ϱ (ϱ - jV v) v p.1 = true) ∨
                ∃ (e : Fin E) (c : Fin (2 ^ (μ - eMinEdge e))),
                  isTether e = false ∧
                  ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> eMinEdge e = c.1),
                      edgeWR e x) >
                    ((∑ x : Fin (2 ^ μ), edgeWR e x) / (2 ^ μ : ℝ)) *
                      ((min (2 ^ eV (src e)) (2 ^ eV (dst e)) : ℕ) : ℝ) +
                      ((F : ℝ) * (B : ℝ)) / (K_1 : ℝ)) ∧
                  ((src e = v ∧ c.1 >>> (eV v - eMinEdge e) = p.1) ∨
                   (dst e = v ∧ (c.1 ^^^ ((θPerm idx (shiftFin e)).1 >>> eMinEdge e)) >>> (eV v - eMinEdge e) = p.1)))
              (Classical.propDecidable _)
              (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> (ϱ - jV v) = p.1),
                loadR v x) 0) / (numH : ℝ) ≤
        (3 / (F : ℝ) + 368 * ((F : ℝ) ^ (-(7 : ℝ) / 8)) + 6 * ((K_1 : ℝ) ^ 2) / (F : ℝ)) *
          (M_real + σ) := by
      have hsubst : ∀ (f g : Fin H → ℕ) (m₁ m₂ : ℝ), f = g → m₁ = m₂ →
          (∑ idx : Fin numH,
            ∑ v : Fin H, ∑ p : Fin (2 ^ (μ - g v)),
              @ite ℝ
                ((Nat.rec
                  (fun _ v p => decide ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
                      (θPerm idx x).1 >>> (ϱ - ϱ) = p), loadR v x) > 2 * (F : ℝ) * (B : ℝ)))
                  (fun rem prev r' v p =>
                    if r' ≤ rem then prev r' v p
                    else
                      let j := ϱ - (rem + 1)
                      decide ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
                        (θPerm idx x).1 >>> (ϱ - j) = p), loadR v x) > 2 * (F : ℝ) * (B : ℝ)) ||
                      prev rem v (2 * p) || prev rem v (2 * p + 1) ||
                      (List.finRange E).any fun e =>
                        let s := if isTether e then 64 * Nat.clog 2 (2 * (2 * D_full)) else 64 * Nat.clog 2 (2 * Δ)
                        if 1 ≤ s ∧ s ≤ rem + 1 then
                          let τs := (θPerm idx (shiftFin e)).1 >>> (ϱ - (j + s))
                          (List.range (2 ^ s)).any fun q =>
                            let p' := ((p <<< s) ^^^ q) ^^^ τs
                            (decide (src e = v) && prev (rem + 1 - s) (dst e) p') ||
                            (decide (dst e = v) && prev (rem + 1 - s) (src e) p')
                        else false) ϱ (ϱ - (ϱ - g v)) v p.1 = true) ∨
                  ∃ (e : Fin E) (c : Fin (2 ^ (μ - min (g (src e)) (g (dst e))))),
                    isTether e = false ∧
                    ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> min (g (src e)) (g (dst e)) = c.1),
                        edgeWR e x) >
                      ((∑ x : Fin (2 ^ μ), edgeWR e x) / (2 ^ μ : ℝ)) *
                        ((min (2 ^ g (src e)) (2 ^ g (dst e)) : ℕ) : ℝ) +
                        ((F : ℝ) * (B : ℝ)) / (K_1 : ℝ)) ∧
                    ((src e = v ∧ c.1 >>> (g v - min (g (src e)) (g (dst e))) = p.1) ∨
                     (dst e = v ∧ (c.1 ^^^ ((θPerm idx (shiftFin e)).1 >>> min (g (src e)) (g (dst e)))) >>> (g v - min (g (src e)) (g (dst e))) = p.1)))
                (Classical.propDecidable _)
                (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> (ϱ - (ϱ - g v)) = p.1),
                  loadR v x) 0) / (numH : ℝ) ≤
          (3 / (F : ℝ) + 368 * ((F : ℝ) ^ (-(7 : ℝ) / 8)) + 6 * ((K_1 : ℝ) ^ 2) / (F : ℝ)) *
            (m₂ + σ) →
          (∑ idx : Fin numH,
            ∑ v : Fin H, ∑ p : Fin (2 ^ (μ - f v)),
              @ite ℝ
                ((Nat.rec
                  (fun _ v p => decide ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
                      (θPerm idx x).1 >>> (ϱ - ϱ) = p), loadR v x) > 2 * (F : ℝ) * (B : ℝ)))
                  (fun rem prev r' v p =>
                    if r' ≤ rem then prev r' v p
                    else
                      let j := ϱ - (rem + 1)
                      decide ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
                        (θPerm idx x).1 >>> (ϱ - j) = p), loadR v x) > 2 * (F : ℝ) * (B : ℝ)) ||
                      prev rem v (2 * p) || prev rem v (2 * p + 1) ||
                      (List.finRange E).any fun e =>
                        let s := if isTether e then 64 * Nat.clog 2 (2 * (2 * D_full)) else 64 * Nat.clog 2 (2 * Δ)
                        if 1 ≤ s ∧ s ≤ rem + 1 then
                          let τs := (θPerm idx (shiftFin e)).1 >>> (ϱ - (j + s))
                          (List.range (2 ^ s)).any fun q =>
                            let p' := ((p <<< s) ^^^ q) ^^^ τs
                            (decide (src e = v) && prev (rem + 1 - s) (dst e) p') ||
                            (decide (dst e = v) && prev (rem + 1 - s) (src e) p')
                        else false) ϱ (ϱ - (ϱ - f v)) v p.1 = true) ∨
                  ∃ (e : Fin E) (c : Fin (2 ^ (μ - min (f (src e)) (f (dst e))))),
                    isTether e = false ∧
                    ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> min (f (src e)) (f (dst e)) = c.1),
                        edgeWR e x) >
                      ((∑ x : Fin (2 ^ μ), edgeWR e x) / (2 ^ μ : ℝ)) *
                        ((min (2 ^ f (src e)) (2 ^ f (dst e)) : ℕ) : ℝ) +
                        ((F : ℝ) * (B : ℝ)) / (K_1 : ℝ)) ∧
                    ((src e = v ∧ c.1 >>> (f v - min (f (src e)) (f (dst e))) = p.1) ∨
                     (dst e = v ∧ (c.1 ^^^ ((θPerm idx (shiftFin e)).1 >>> min (f (src e)) (f (dst e)))) >>> (f v - min (f (src e)) (f (dst e))) = p.1)))
                (Classical.propDecidable _)
                (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> (ϱ - (ϱ - f v)) = p.1),
                  loadR v x) 0) / (numH : ℝ) ≤
          (3 / (F : ℝ) + 368 * ((F : ℝ) ^ (-(7 : ℝ) / 8)) + 6 * ((K_1 : ℝ) ^ 2) / (F : ℝ)) *
            (m₁ + σ) := fun f g m₁ m₂ hfg hm h => by subst hfg; subst hm; exact h
      exact hsubst eV _ M_real _ heV_eq hM_eq hcb_exp_raw
    have hbad_eq : ∀ idx : Fin numH,
        (badLoadNat idx : ℝ) / (S_scale : ℝ) =
        ∑ v : Fin H, ∑ p : Fin (2 ^ (μ - eV v)),
          @ite ℝ
            ((Nat.rec
              (fun _ v p => decide ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
                  (θPerm idx x).1 >>> (ϱ - ϱ) = p), loadR v x) > 2 * (F : ℝ) * (B : ℝ)))
              (fun rem prev r' v p =>
                if r' ≤ rem then prev r' v p
                else
                  let j := ϱ - (rem + 1)
                  decide ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
                    (θPerm idx x).1 >>> (ϱ - j) = p), loadR v x) > 2 * (F : ℝ) * (B : ℝ)) ||
                  prev rem v (2 * p) || prev rem v (2 * p + 1) ||
                  (List.finRange E).any fun e =>
                    let s := if isTether e then 64 * Nat.clog 2 (2 * (2 * D_full)) else 64 * Nat.clog 2 (2 * Δ)
                    if 1 ≤ s ∧ s ≤ rem + 1 then
                      let τs := (θPerm idx (shiftFin e)).1 >>> (ϱ - (j + s))
                      (List.range (2 ^ s)).any fun q =>
                        let p' := ((p <<< s) ^^^ q) ^^^ τs
                        (decide (src e = v) && prev (rem + 1 - s) (dst e) p') ||
                        (decide (dst e = v) && prev (rem + 1 - s) (src e) p')
                    else false) ϱ (ϱ - jV v) v p.1 = true) ∨
              ∃ (e : Fin E) (c : Fin (2 ^ (μ - eMinEdge e))),
                isTether e = false ∧
                ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> eMinEdge e = c.1),
                    edgeWR e x) >
                  ((∑ x : Fin (2 ^ μ), edgeWR e x) / (2 ^ μ : ℝ)) *
                    ((min (2 ^ eV (src e)) (2 ^ eV (dst e)) : ℕ) : ℝ) +
                    ((F : ℝ) * (B : ℝ)) / (K_1 : ℝ)) ∧
                ((src e = v ∧ c.1 >>> (eV v - eMinEdge e) = p.1) ∨
                 (dst e = v ∧ (c.1 ^^^ ((θPerm idx (shiftFin e)).1 >>> eMinEdge e)) >>> (eV v - eMinEdge e) = p.1)))
            (Classical.propDecidable _)
            (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => (θPerm idx x).1 >>> (ϱ - jV v) = p.1),
              loadR v x) 0 := by
      intro idx
      dsimp only [badLoadNat]
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hiff := isBadNat_iff_real (F := F) (B := B) hK1_pos
        isFrozen src dst shift width actInc eV (fun v => le_trans (heV_bounds v).2 hϱμ)
        (θVal idx) (hθ_lt idx) hnoFF hactInc_iff (fun v p => baseMarkNat idx v (jV v) p) v p
      rw [hbm_eq idx v (jV v) p.1] at hiff
      by_cases hb : isBadNat idx v p.1 = true
      · rw [if_pos hb]; split_ifs with hc
        · dsimp only [subLoadNat, loadR]; rw [Nat.cast_sum, Finset.sum_div]; rfl
        · exact absurd (hiff.mp hb) hc
      · rw [if_neg hb]; split_ifs with hc
        · exact absurd (hiff.mpr hc) hb
        · rw [Nat.cast_zero, zero_div]
    have hcb_rew : (∑ idx : Fin numH, (badLoadNat idx : ℝ) / (S_scale : ℝ)) / (numH : ℝ) ≤
        (3 / (F : ℝ) + 368 * ((F : ℝ) ^ (-(7 : ℝ) / 8)) + 6 * ((K_1 : ℝ) ^ 2) / (F : ℝ)) *
          (M_real + σ) := by
      have hsum_eq : (∑ idx : Fin numH, (badLoadNat idx : ℝ) / (S_scale : ℝ)) =
          ∑ idx : Fin numH, _ := Finset.sum_congr rfl fun idx _ => hbad_eq idx
      rw [hsum_eq]; exact hcb_exp
    have hMσ_nonneg : 0 ≤ M_real + σ := by
      have hM_nn : 0 ≤ M_real := div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (le_of_lt hSpos)
      have hσ_nn : 0 ≤ σ := le_trans (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)) hσ_cb
      linarith
    calc (W_det : ℝ) * ((∑ idx : Fin numH, (badLoadNat idx : ℝ) / (S_scale : ℝ)) / (numH : ℝ))
        ≤ (W_det : ℝ) * ((3 / (F : ℝ) + 368 * ((F : ℝ) ^ (-(7 : ℝ) / 8)) +
            6 * ((K_1 : ℝ) ^ 2) / (F : ℝ)) * (M_real + σ)) :=
          mul_le_mul_of_nonneg_left hcb_rew (Nat.cast_nonneg W_det)
      _ = ((W_det : ℝ) * (3 / (F : ℝ) + 368 * ((F : ℝ) ^ (-(7 : ℝ) / 8)) +
            6 * ((K_1 : ℝ) ^ 2) / (F : ℝ))) * (M_real + σ) := by ring
      _ ≤ 1 * (M_real + σ) := mul_le_mul_of_nonneg_right hrpow_le hMσ_nonneg
      _ = M_real + σ := one_mul _
  exact ⟨⟨heV_bounds, heV_smooth, hbase_cnt⟩,
         ⟨fun idx v x => (hjUnm_all idx).1 v x,
          fun idx v x h => (hjUnm_all idx).2.1 v x h,
          fun idx e x => (hjUnm_all idx).2.2 e x⟩,
         ⟨hq_props.1, hq_props.2, fun v a₁ a₂ pr₁ pr₂ s₁ s₂ _ => hci.2 v a₁ a₂ pr₁ pr₂ s₁ s₂⟩,
         hbad_exp, hgood_subLoad, hgood_co⟩

private lemma reset_prep_partB
    (H E μ Δ B u S_scale numH K_1 y w₀ fExp : ℕ)
    (hu_pos : 1 ≤ u) (huB : u ≤ B) (hS : 1 ≤ S_scale) (hK1_pos : 1 ≤ K_1)
    (hw0_pos : 1 ≤ w₀)
    (hY_dvd_2F : 2 ^ y ∣ 2 * 2 ^ fExp) (h2Y2w : 2 * (2 ^ y) ^ 2 * w₀ ≤ 2 ^ fExp)
    (isFrozen : Fin H → Bool) (src dst : Fin E → Fin H)
    (shift : Fin E → (Fin μ → Bool)) (width : Fin E → (Fin μ → Bool) → ℕ)
    (loadNat : Fin H → (Fin μ → Bool) → ℕ)
    (actInc : Fin H → Fin Δ → Option (Fin E × Bool))
    (θVal : Fin numH → ℕ → ℕ)
    (hθ_xor : ∀ (idx : Fin numH) (x y : Fin (2 ^ μ)),
      θVal idx (x.1 ^^^ y.1) = θVal idx x.1 ^^^ θVal idx y.1)
    (hθ_bij : ∀ idx : Fin numH,
      Function.Bijective fun x : Fin (2 ^ μ) =>
        (⟨θVal idx x.1 % 2 ^ μ, Nat.mod_lt _ (Nat.two_pow_pos μ)⟩ : Fin (2 ^ μ)))
    (eV : Fin H → ℕ)
    (isBadNat : Fin numH → Fin H → ℕ → Bool)
    (hactInc_iff : ∀ v : Fin H, isFrozen v = false →
      ∀ (e : Fin E) (isDst : Bool),
        ((!isFrozen (src e) && !isFrozen (dst e)) = true ∧ (if isDst then dst e = v else src e = v)) ↔
          ∃ idx : Fin Δ, actInc v idx = some (e, isDst))
    (hact_dvd : ∀ e x, (!isFrozen (src e) && !isFrozen (dst e)) = true → u ∣ width e x)
    (hload_le : ∀ v x, loadNat v x ≤ S_scale * B)
    (hq_pos : ∀ e : Fin E, 1 ≤
      let eMin := min (eV (src e)) (eV (dst e))
      let sumW := ∑ x : Fin (2 ^ μ), if (!isFrozen (src e) && !isFrozen (dst e)) then width e (natToBits x.1) else 0
      let numC := sumW * K_1 + 2 ^ (μ - eMin) * 2 ^ fExp * B
      let denC := 2 ^ (μ - eMin) * K_1
      (numC * 2 ^ y + denC * (8 * 2 ^ fExp * B) - 1) / (denC * (8 * 2 ^ fExp * B)))
    (hq_sum : ∀ v : Fin H, isFrozen v = false →
      (∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) 0 fun pr =>
        let eMin := min (eV (src pr.1)) (eV (dst pr.1))
        let sumW := ∑ x : Fin (2 ^ μ), if (!isFrozen (src pr.1) && !isFrozen (dst pr.1)) then width pr.1 (natToBits x.1) else 0
        let numC := sumW * K_1 + 2 ^ (μ - eMin) * 2 ^ fExp * B
        let denC := 2 ^ (μ - eMin) * K_1
        2 ^ (eV v - eMin) * ((numC * 2 ^ y + denC * (8 * 2 ^ fExp * B) - 1) / (denC * (8 * 2 ^ fExp * B)))) < 2 ^ y / 2)
    (hgood_subLoad : ∀ idx v (p : Fin (2 ^ (μ - eV v))),
      isBadNat idx v p.1 = false →
      ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal idx x.1 >>> eV v = p.1),
        loadNat v (natToBits x.1) ≤ 2 * 2 ^ fExp * S_scale * B)
    (hgood_co : ∀ idx v x aIdx pr,
      isFrozen v = false →
      isBadNat idx v (θVal idx (bitsToNat x) >>> eV v) = false →
      actInc v aIdx = some pr →
      let eMin := min (eV (src pr.1)) (eV (dst pr.1))
      let sumW := ∑ x' : Fin (2 ^ μ), if (!isFrozen (src pr.1) && !isFrozen (dst pr.1)) then width pr.1 (natToBits x'.1) else 0
      let numC := sumW * K_1 + 2 ^ (μ - eMin) * 2 ^ fExp * B
      let denC := 2 ^ (μ - eMin) * K_1
      let xSrc := if pr.2 then xorVec x (shift pr.1) else x
      let c := θVal idx (bitsToNat xSrc) >>> eMin
      let cLoad := ∑ x' ∈ Finset.univ.filter (fun x' : Fin (2 ^ μ) => θVal idx x'.1 >>> eMin = c),
        if (!isFrozen (src pr.1) && !isFrozen (dst pr.1)) then width pr.1 (natToBits x'.1) else 0
      decide (cLoad * denC > numC) = false) :
    let Y : ℕ := 2 ^ y
    let F : ℕ := 2 ^ fExp
    let isActEdge : Fin E → Bool := fun e => !isFrozen (src e) && !isFrozen (dst e)
    let outWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
      ∑ e ∈ Finset.univ.filter (fun e => src e = v), width e x
    let inWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
      ∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e (xorVec x (shift e))
    let eMinEdge (e : Fin E) : ℕ := min (eV (src e)) (eV (dst e))
    let sumWEdge (e : Fin E) : ℕ :=
      ∑ x : Fin (2 ^ μ), if isActEdge e then width e (natToBits x.1) else 0
    let numCap (e : Fin E) : ℕ :=
      sumWEdge e * K_1 + 2 ^ (μ - eMinEdge e) * F * B
    let denCap (e : Fin E) : ℕ :=
      2 ^ (μ - eMinEdge e) * K_1
    let qOfEdge (e : Fin E) : ℕ :=
      (numCap e * Y + denCap e * (8 * F * B) - 1) / (denCap e * (8 * F * B))
    let C_out : ℕ := (8 * F * B) / (Y * u) + 1
    let contactOff (v : Fin H) (aIdx : Fin Δ) (subC : ℕ) : ℕ :=
      (∑ a' ∈ Finset.univ.filter (fun a' : Fin Δ => a'.1 < aIdx.1),
        Option.elim (actInc v a') 0 fun pr =>
          2 ^ (eV v - eMinEdge pr.1) * qOfEdge pr.1) +
      Option.elim (actInc v aIdx) 0 fun pr => subC * qOfEdge pr.1
    let isZeroAct (v : Fin H) (x : Fin μ → Bool) : Bool :=
      !isFrozen v && decide (outWidth v x + inWidth v x = 0)
    let binStep : ℕ := (2 * F / Y) * S_scale * B
    let termPref (idx : Fin numH) (v : Fin H) (x : Fin μ → Bool) : ℕ :=
      let bx := θVal idx (bitsToNat x)
      let p := bx >>> eV v
      let off := bx % 2 ^ eV v
      ∑ x' ∈ Finset.univ.filter (fun x' : Fin (2 ^ μ) =>
          isZeroAct v (natToBits x'.1) = false ∧
          θVal idx x'.1 >>> eV v = p ∧
          θVal idx x'.1 % 2 ^ eV v < off),
        loadNat v (natToBits x'.1)
    let termOf (idx : Fin numH) (v : Fin H) (x : Fin μ → Bool) : Fin Y :=
      ⟨min (Y - 1) (termPref idx v x / binStep),
        Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (Nat.two_pow_pos y) Nat.zero_lt_one)⟩
    let edgeWidthAt (e : Fin E) (isDst : Bool) (x : Fin μ → Bool) : ℕ :=
      if isDst then width e (xorVec x (shift e)) else width e x
    let unitRank (idx : Fin numH) (e : Fin E) (xSrc : Fin μ → Bool) (chunk : ℕ) : ℕ :=
      let eMin := eMinEdge e
      let bSrc := θVal idx (bitsToNat xSrc)
      let c := bSrc >>> eMin
      let off := bSrc % 2 ^ eMin
      (∑ x' ∈ Finset.univ.filter (fun x' : Fin (2 ^ μ) =>
          θVal idx x'.1 >>> eMin = c ∧
          θVal idx x'.1 % 2 ^ eMin < off),
        (width e (natToBits x'.1) / u)) + chunk
    let unitOutTerm (idx : Fin numH) (v : Fin H) (x : Fin μ → Bool)
        (aIdx : Fin Δ) (chunk : ℕ) : Fin Y :=
      Option.elim (actInc v aIdx) ⟨0, Nat.two_pow_pos y⟩ fun pr =>
        let e := pr.1; let isDst := pr.2
        let xSrc := if isDst then xorVec x (shift e) else x
        let d := eV v - eMinEdge e
        let subC := (θVal idx (bitsToNat x) >>> eMinEdge e) % 2 ^ d
        let rk := unitRank idx e xSrc chunk
        let t := rk / C_out
        ⟨min (Y - 1) (contactOff v aIdx subC + t),
          Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (Nat.two_pow_pos y) Nat.zero_lt_one)⟩
    let unitsAToJ (idx : Fin numH) (v : Fin H) (p : ℕ) (a j : Fin Y) : ℕ :=
      ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
          isZeroAct v (natToBits x.1) = false ∧
          θVal idx x.1 >>> eV v = p ∧
          termOf idx v (natToBits x.1) = a),
        ∑ aIdx : Fin Δ,
          Option.elim (actInc v aIdx) 0 fun pr =>
            (Finset.univ.filter fun ch : Fin (edgeWidthAt pr.1 pr.2 (natToBits x.1) / u) =>
              unitOutTerm idx v (natToBits x.1) aIdx ch.1 = j).card
    (∀ idx v (p : Fin (2 ^ (μ - eV v))) (a : Fin Y),
      isFrozen v = false → isBadNat idx v p.1 = false →
      (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
          isZeroAct v (natToBits x.1) = false ∧
          θVal idx x.1 >>> eV v = p.1 ∧
          termOf idx v (natToBits x.1) = a),
        loadNat v (natToBits x.1)) ≤ (3 * F / Y) * S_scale * B) ∧
    ((∀ idx v x aIdx pr ch,
       isFrozen v = false →
       isBadNat idx v (θVal idx (bitsToNat x) >>> eV v) = false →
       actInc v aIdx = some pr →
       ch < edgeWidthAt pr.1 pr.2 x / u →
       let xSrc := if pr.2 then xorVec x (shift pr.1) else x
       let d := eV v - eMinEdge pr.1
       let subC := (θVal idx (bitsToNat x) >>> eMinEdge pr.1) % 2 ^ d
       let rk := unitRank idx pr.1 xSrc ch
       rk / C_out < qOfEdge pr.1 ∧
       (unitOutTerm idx v x aIdx ch).1 = contactOff v aIdx subC + rk / C_out ∧
       contactOff v aIdx subC + rk / C_out < Y / 2) ∧
     (∀ idx v (p : Fin (2 ^ (μ - eV v))) (j : Fin Y),
       isFrozen v = false → isBadNat idx v p.1 = false →
       (∑ a : Fin Y, unitsAToJ idx v p.1 a j) ≤ C_out) ∧
     (∀ idx e (x₁ x₂ : Fin μ → Bool) ch₁ ch₂,
       θVal idx (bitsToNat x₁) >>> eMinEdge e = θVal idx (bitsToNat x₂) >>> eMinEdge e →
       ch₁ < width e x₁ / u → ch₂ < width e x₂ / u →
       unitRank idx e x₁ ch₁ = unitRank idx e x₂ ch₂ →
       x₁ = x₂ ∧ ch₁ = ch₂)) := by
  intro Y F isActEdge outWidth inWidth eMinEdge sumWEdge numCap denCap qOfEdge
    C_out contactOff isZeroAct binStep termPref termOf edgeWidthAt unitRank unitOutTerm
    unitsAToJ
  let contactLoadNat (idx : Fin numH) (e : Fin E) (c : ℕ) : ℕ :=
    ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal idx x.1 >>> eMinEdge e = c),
      if isActEdge e then width e (natToBits x.1) else 0
  have hB_pos : 1 ≤ B := le_trans hu_pos huB
  have hF_pos : 1 ≤ F := Nat.one_le_two_pow
  have hθ_inj : ∀ idx : Fin numH, Function.Injective fun x : Fin (2 ^ μ) => θVal idx x.1 := by
    intro idx x₁ x₂ h
    dsimp only at h
    exact (hθ_bij idx).1 (show (⟨θVal idx x₁.1 % 2 ^ μ, _⟩ : Fin (2 ^ μ)) =
      ⟨θVal idx x₂.1 % 2 ^ μ, _⟩ from Fin.ext (by dsimp only; rw [h]))
  have hci := contact_intervals_props eV src dst actInc qOfEdge
  -- 5. Good-base input-terminal dealing
  have hY_le_F : Y ≤ F := by
    dsimp only [Y, F]
    have h1 : 2 ^ y ≤ (2 ^ y) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
    have h2 : (2 ^ y) ^ 2 ≤ 2 * (2 ^ y) ^ 2 * w₀ := by nlinarith
    exact le_trans (le_trans h1 h2) h2Y2w
  have hY_dvd_F : Y ∣ F :=
    Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hY_le_F)
  have hbin_deal : ∀ idx v (p : Fin (2 ^ (μ - eV v))) (a : Fin Y),
      isFrozen v = false → isBadNat idx v p.1 = false →
      (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
          isZeroAct v (natToBits x.1) = false ∧
          θVal idx x.1 >>> eV v = p.1 ∧
          termOf idx v (natToBits x.1) = a),
        loadNat v (natToBits x.1)) ≤ (3 * F / Y) * S_scale * B := by
    intro idx v p a _ hnb
    set S := Finset.univ.filter (fun x : Fin (2 ^ μ) =>
      isZeroAct v (natToBits x.1) = false ∧ θVal idx x.1 >>> eV v = p.1)
    have hkey_inj : ∀ x ∈ S, ∀ y ∈ S, θVal idx x.1 % 2 ^ eV v = θVal idx y.1 % 2 ^ eV v → x = y := by
      intro x hx y hy hmod
      have hx' := (Finset.mem_filter.mp hx).2.2
      have hy' := (Finset.mem_filter.mp hy).2.2
      have heq : θVal idx x.1 = θVal idx y.1 := by
        have h1 := Nat.div_add_mod (θVal idx x.1) (2 ^ eV v)
        have h2 := Nat.div_add_mod (θVal idx y.1) (2 ^ eV v)
        rw [Nat.shiftRight_eq_div_pow] at hx' hy'
        rw [hx'] at h1; rw [hy'] at h2; rw [← h1, ← h2, hmod]
      exact hθ_inj idx heq
    have hF_div_Y_ge1 : 1 ≤ F / Y := Nat.div_pos hY_le_F (Nat.two_pow_pos y)
    have hstep_pos : 1 ≤ binStep := by
      dsimp only [binStep]
      have h2F : 1 ≤ 2 * F / Y := by
        have h1 : 2 * F / Y = 2 * (F / Y) := Nat.mul_div_assoc 2 hY_dvd_F
        omega
      exact Nat.mul_pos (Nat.mul_pos h2F hS) hB_pos
    have hY_step : Y * binStep = 2 * F * S_scale * B := by
      dsimp only [binStep]
      calc Y * ((2 * F / Y) * S_scale * B) = (Y * (2 * F / Y)) * S_scale * B := by ring
        _ = 2 * F * S_scale * B := by rw [Nat.mul_div_cancel' hY_dvd_2F]
    have htot : ∑ x ∈ S, loadNat v (natToBits x.1) ≤ Y * binStep := by
      rw [hY_step]
      have hsub : S ⊆ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal idx x.1 >>> eV v = p.1) := by
        intro x hx
        rw [Finset.mem_filter] at hx ⊢; exact ⟨Finset.mem_univ _, hx.2.2⟩
      exact le_trans (Finset.sum_le_sum_of_subset hsub) (hgood_subLoad idx v p hnb)
    have hpb := prefix_bin_sum_le S (fun x => θVal idx x.1 % 2 ^ eV v)
      hkey_inj (fun x => loadNat v (natToBits x.1)) (S_scale * B) binStep Y hstep_pos (Nat.two_pow_pos y)
      (fun x _ => hload_le v (natToBits x.1)) htot a
    have hfilt_eq : Finset.univ.filter (fun x : Fin (2 ^ μ) =>
        isZeroAct v (natToBits x.1) = false ∧ θVal idx x.1 >>> eV v = p.1 ∧
        termOf idx v (natToBits x.1) = a) =
        S.filter (fun x =>
          (⟨min (Y - 1) ((∑ y ∈ S.filter (fun y => θVal idx y.1 % 2 ^ eV v < θVal idx x.1 % 2 ^ eV v),
              loadNat v (natToBits y.1)) / binStep),
            Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (Nat.two_pow_pos y) Nat.zero_lt_one)⟩ : Fin Y) = a) := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hz, hp, ht⟩
        refine ⟨⟨hz, hp⟩, ?_⟩
        rw [← ht]; apply Fin.ext; dsimp only [termOf, termPref]
        congr 2; congr 1
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          bitsToNat_natToBits x.2, hp, and_assoc]
      · rintro ⟨⟨hz, hp⟩, ht⟩
        refine ⟨hz, hp, ?_⟩
        rw [← ht]; apply Fin.ext; dsimp only [termOf, termPref]
        congr 2; congr 1
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          bitsToNat_natToBits x.2, hp, and_assoc]
    rw [hfilt_eq]
    have hstep_add : binStep + S_scale * B ≤ (3 * F / Y) * S_scale * B := by
      dsimp only [binStep]
      have h2 : 2 * F / Y = 2 * (F / Y) := Nat.mul_div_assoc 2 hY_dvd_F
      have h3 : 3 * F / Y = 3 * (F / Y) := Nat.mul_div_assoc 3 hY_dvd_F
      rw [h2, h3]
      have : (2 * (F / Y) + 1) * (S_scale * B) ≤ 3 * (F / Y) * (S_scale * B) :=
        Nat.mul_le_mul_right _ (by omega)
      linarith
    exact le_trans hpb hstep_add
  -- 6. Good-base output-terminal non-overflow, capacity, and `unitRank` injectivity
  have hur_all : ∀ idx e,
      (∀ (x₁ x₂ : Fin μ → Bool) ch₁ ch₂,
        θVal idx (bitsToNat x₁) >>> eMinEdge e = θVal idx (bitsToNat x₂) >>> eMinEdge e →
        ch₁ < width e x₁ / u → ch₂ < width e x₂ / u →
        unitRank idx e x₁ ch₁ = unitRank idx e x₂ ch₂ → x₁ = x₂ ∧ ch₁ = ch₂) ∧
      (∀ (xSrc : Fin μ → Bool) ch, ch < width e xSrc / u →
        unitRank idx e xSrc ch <
          ∑ x' ∈ Finset.univ.filter (fun x' : Fin (2 ^ μ) =>
              θVal idx x'.1 >>> eMinEdge e = θVal idx (bitsToNat xSrc) >>> eMinEdge e),
            (width e (natToBits x'.1) / u)) :=
    fun idx e => unitRank_inj_and_lt hu_pos eV src dst width (θVal idx) (hθ_inj idx) e
  have hout_nonov : ∀ idx v x aIdx pr ch,
      isFrozen v = false →
      isBadNat idx v (θVal idx (bitsToNat x) >>> eV v) = false →
      actInc v aIdx = some pr →
      ch < edgeWidthAt pr.1 pr.2 x / u →
      let xSrc := if pr.2 then xorVec x (shift pr.1) else x
      let d := eV v - eMinEdge pr.1
      let subC := (θVal idx (bitsToNat x) >>> eMinEdge pr.1) % 2 ^ d
      let rk := unitRank idx pr.1 xSrc ch
      rk / C_out < qOfEdge pr.1 ∧
      (unitOutTerm idx v x aIdx ch).1 = contactOff v aIdx subC + rk / C_out ∧
      contactOff v aIdx subC + rk / C_out < Y / 2 := by
    intro idx v x aIdx pr ch hv hnb ha hch xSrc d subC rk
    have hact_end := (hactInc_iff v hv pr.1 pr.2).mpr ⟨aIdx, ha⟩
    have hch' : ch < width pr.1 xSrc / u := by
      cases h2 : pr.2 <;> simp [xSrc, edgeWidthAt, h2] at hch ⊢ <;> exact hch
    have hrk_lt := (hur_all idx pr.1).2 xSrc ch hch'
    set c := θVal idx (bitsToNat xSrc) >>> eMinEdge pr.1
    have hcl_eq : (∑ x' ∈ Finset.univ.filter (fun x' : Fin (2 ^ μ) => θVal idx x'.1 >>> eMinEdge pr.1 = c),
        (width pr.1 (natToBits x'.1) / u)) * u = contactLoadNat idx pr.1 c := by
      dsimp only [contactLoadNat]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [if_pos hact_end.1, Nat.div_mul_cancel (hact_dvd pr.1 _ hact_end.1)]
    have hco_false := hgood_co idx v x aIdx pr hv hnb ha
    have hcl_le : contactLoadNat idx pr.1 c * denCap pr.1 ≤ numCap pr.1 := by
      rw [decide_eq_false_iff_not, gt_iff_lt, not_lt] at hco_false; exact hco_false
    have hrk_div_lt : rk / C_out < qOfEdge pr.1 := by
      have hC_ge : 8 * F * B < C_out * (Y * u) := by
        dsimp only [C_out, Y]; rw [mul_comm (_ + 1)]
        exact Nat.lt_mul_div_succ (8 * F * B) (Nat.mul_pos (Nat.two_pow_pos y) hu_pos)
      have hq_ge : numCap pr.1 * Y ≤ qOfEdge pr.1 * (denCap pr.1 * (8 * F * B)) := by
        dsimp only [qOfEdge]
        set D := denCap pr.1 * (8 * F * B)
        have hD_pos : 0 < D :=
          Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) hK1_pos)
            (Nat.mul_pos (Nat.mul_pos (by omega) hF_pos) hB_pos)
        have h1 := Nat.lt_mul_div_succ (numCap pr.1 * Y + D - 1) hD_pos
        have hnum_pos : 1 ≤ numCap pr.1 * Y := by
          dsimp only [numCap]
          have hpos1 : 0 < sumWEdge pr.1 * K_1 + 2 ^ (μ - eMinEdge pr.1) * F * B :=
            Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) hF_pos) hB_pos)
              (Nat.le_add_left _ _)
          exact Nat.mul_pos hpos1 (Nat.two_pow_pos y)
        rw [Nat.mul_add, Nat.mul_one, mul_comm D] at h1
        omega
      have hrk_u : (rk + 1) * u ≤ contactLoadNat idx pr.1 c := by
        rw [← hcl_eq]; exact Nat.mul_le_mul_right u hrk_lt
      have hden_pos : 0 < denCap pr.1 := Nat.mul_pos (Nat.two_pow_pos _) hK1_pos
      have h1 : (rk + 1) * u * denCap pr.1 * Y ≤ qOfEdge pr.1 * (denCap pr.1 * (8 * F * B)) := by
        calc (rk + 1) * u * denCap pr.1 * Y
            ≤ contactLoadNat idx pr.1 c * denCap pr.1 * Y :=
              Nat.mul_le_mul_right Y (Nat.mul_le_mul_right (denCap pr.1) hrk_u)
          _ ≤ numCap pr.1 * Y := Nat.mul_le_mul_right Y hcl_le
          _ ≤ qOfEdge pr.1 * (denCap pr.1 * (8 * F * B)) := hq_ge
      have h2 : qOfEdge pr.1 * (denCap pr.1 * (8 * F * B)) <
          qOfEdge pr.1 * (denCap pr.1 * (C_out * (Y * u))) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hC_ge hden_pos) (hq_pos pr.1)
      have h3 : rk * (u * denCap pr.1 * Y) < (qOfEdge pr.1 * C_out) * (u * denCap pr.1 * Y) := by
        have hpos : 0 < u * denCap pr.1 * Y :=
          Nat.mul_pos (Nat.mul_pos hu_pos hden_pos) (Nat.two_pow_pos y)
        have hlt_rk : rk * (u * denCap pr.1 * Y) < (rk + 1) * (u * denCap pr.1 * Y) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self rk) hpos
        have hlhs : (rk + 1) * (u * denCap pr.1 * Y) = (rk + 1) * u * denCap pr.1 * Y := by ring
        have hrhs : qOfEdge pr.1 * (denCap pr.1 * (C_out * (Y * u))) =
            (qOfEdge pr.1 * C_out) * (u * denCap pr.1 * Y) := by ring
        linarith
      have hlt : rk < qOfEdge pr.1 * C_out := Nat.lt_of_mul_lt_mul_right h3
      exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr hlt
    have hlt_half : contactOff v aIdx subC + rk / C_out < Y / 2 :=
      lt_trans (hci.1 v aIdx pr subC (rk / C_out) ha (Nat.mod_lt _ (Nat.two_pow_pos d)) hrk_div_lt)
        (hq_sum v hv)
    have hlt_Y1 : contactOff v aIdx subC + rk / C_out ≤ Y - 1 := by
      have : Y / 2 ≤ Y := Nat.div_le_self Y 2
      omega
    refine ⟨hrk_div_lt, ?_, hlt_half⟩
    dsimp only [unitOutTerm]; rw [ha]; dsimp only [Option.elim]
    exact min_eq_right hlt_Y1
  have hout_cap : ∀ idx v (p : Fin (2 ^ (μ - eV v))) (j : Fin Y),
      isFrozen v = false → isBadNat idx v p.1 = false →
      (∑ a : Fin Y, unitsAToJ idx v p.1 a j) ≤ C_out := by
    intro idx v p j hv hnb
    -- Rewrite LHS as cardinality of triples `(x, aIdx, ch)` targeting `j`
    set S_x := Finset.univ.filter (fun x : Fin (2 ^ μ) =>
      isZeroAct v (natToBits x.1) = false ∧ θVal idx x.1 >>> eV v = p.1)
    have hsum_eq : (∑ a : Fin Y, unitsAToJ idx v p.1 a j) =
        ∑ x ∈ S_x, ∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) 0 fun pr =>
          (Finset.univ.filter fun ch : Fin (edgeWidthAt pr.1 pr.2 (natToBits x.1) / u) =>
            unitOutTerm idx v (natToBits x.1) aIdx ch.1 = j).card := by
      dsimp only [unitsAToJ]
      have hpart : ∀ x : Fin (2 ^ μ),
          (if isZeroAct v (natToBits x.1) = false ∧ θVal idx x.1 >>> eV v = p.1 then
            ∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) 0 fun pr =>
              (Finset.univ.filter fun ch : Fin (edgeWidthAt pr.1 pr.2 (natToBits x.1) / u) =>
                unitOutTerm idx v (natToBits x.1) aIdx ch.1 = j).card
           else 0) =
          ∑ a : Fin Y,
            if isZeroAct v (natToBits x.1) = false ∧ θVal idx x.1 >>> eV v = p.1 ∧
               termOf idx v (natToBits x.1) = a then
              ∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) 0 fun pr =>
                (Finset.univ.filter fun ch : Fin (edgeWidthAt pr.1 pr.2 (natToBits x.1) / u) =>
                  unitOutTerm idx v (natToBits x.1) aIdx ch.1 = j).card
            else 0 := by
        intro x
        by_cases hx : isZeroAct v (natToBits x.1) = false ∧ θVal idx x.1 >>> eV v = p.1
        · rw [if_pos hx]
          rw [Finset.sum_eq_single (termOf idx v (natToBits x.1))]
          · rw [if_pos ⟨hx.1, hx.2, rfl⟩]
          · intro a _ hne; rw [if_neg (fun h => hne h.2.2.symm)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hx]
          exact (Finset.sum_eq_zero fun a _ => if_neg (fun h => hx ⟨h.1, h.2.1⟩)).symm
      calc (∑ a : Fin Y, ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
              isZeroAct v (natToBits x.1) = false ∧ θVal idx x.1 >>> eV v = p.1 ∧
              termOf idx v (natToBits x.1) = a),
            ∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) 0 fun pr =>
              (Finset.univ.filter fun ch : Fin (edgeWidthAt pr.1 pr.2 (natToBits x.1) / u) =>
                unitOutTerm idx v (natToBits x.1) aIdx ch.1 = j).card)
          = ∑ a : Fin Y, ∑ x : Fin (2 ^ μ),
              if isZeroAct v (natToBits x.1) = false ∧ θVal idx x.1 >>> eV v = p.1 ∧
                 termOf idx v (natToBits x.1) = a then
                ∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) 0 fun pr =>
                  (Finset.univ.filter fun ch : Fin (edgeWidthAt pr.1 pr.2 (natToBits x.1) / u) =>
                    unitOutTerm idx v (natToBits x.1) aIdx ch.1 = j).card
              else 0 := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_filter _ _
        _ = ∑ x : Fin (2 ^ μ), ∑ a : Fin Y, _ := Finset.sum_comm
        _ = ∑ x : Fin (2 ^ μ),
              if isZeroAct v (natToBits x.1) = false ∧ θVal idx x.1 >>> eV v = p.1 then
                ∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) 0 fun pr =>
                  (Finset.univ.filter fun ch : Fin (edgeWidthAt pr.1 pr.2 (natToBits x.1) / u) =>
                    unitOutTerm idx v (natToBits x.1) aIdx ch.1 = j).card
              else 0 := Finset.sum_congr rfl fun x _ => (hpart x).symm
        _ = ∑ x ∈ S_x, _ := (Finset.sum_filter _ _).symm
    rw [hsum_eq]
    -- Define the finite sigma set of all units `(x, aIdx, ch)` targeting `j`
    let T := Finset.univ.filter fun t : Σ (x : Fin (2 ^ μ)) (aIdx : Fin Δ),
        Fin (Option.elim (actInc v aIdx) 0 fun pr => edgeWidthAt pr.1 pr.2 (natToBits x.1) / u) =>
      t.1 ∈ S_x ∧ (actInc v t.2.1).isSome ∧ unitOutTerm idx v (natToBits t.1.1) t.2.1 t.2.2.1 = j
    have hcard_eq : (∑ x ∈ S_x, ∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) 0 fun pr =>
        (Finset.univ.filter fun ch : Fin (edgeWidthAt pr.1 pr.2 (natToBits x.1) / u) =>
          unitOutTerm idx v (natToBits x.1) aIdx ch.1 = j).card) = T.card := by
      have hopt_card : ∀ (o : Option (Fin E × Bool)) (f : Fin E × Bool → ℕ) (P : ℕ → Prop),
          (Option.elim o 0 fun pr => (Finset.univ.filter fun ch : Fin (f pr) => P ch.1).card) =
          (Finset.univ.filter fun ch : Fin (Option.elim o 0 f) => o.isSome = true ∧ P ch.1).card := by
        intro o f P
        cases o with
        | none =>
          dsimp only [Option.elim]
          exact (Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)).symm
        | some pr =>
          dsimp only [Option.elim, Option.isSome]
          congr 1; ext ch
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
      have h1 : ∀ (x : Fin (2 ^ μ)) (aIdx : Fin Δ),
          (Option.elim (actInc v aIdx) 0 fun pr =>
            (Finset.univ.filter fun ch : Fin (edgeWidthAt pr.1 pr.2 (natToBits x.1) / u) =>
              unitOutTerm idx v (natToBits x.1) aIdx ch.1 = j).card) =
          (Finset.univ.filter fun ch : Fin (Option.elim (actInc v aIdx) 0 fun pr =>
              edgeWidthAt pr.1 pr.2 (natToBits x.1) / u) =>
            (actInc v aIdx).isSome = true ∧ unitOutTerm idx v (natToBits x.1) aIdx ch.1 = j).card := by
        intro x aIdx
        convert hopt_card (actInc v aIdx)
          (fun pr => edgeWidthAt pr.1 pr.2 (natToBits x.1) / u)
          (fun ch => unitOutTerm idx v (natToBits x.1) aIdx ch = j)
      simp_rw [h1]
      rw [show (∑ x ∈ S_x, ∑ aIdx : Fin Δ,
            (Finset.univ.filter fun ch : Fin (Option.elim (actInc v aIdx) 0 fun pr =>
                edgeWidthAt pr.1 pr.2 (natToBits x.1) / u) =>
              (actInc v aIdx).isSome ∧ unitOutTerm idx v (natToBits x.1) aIdx ch.1 = j).card) =
          ∑ x : Fin (2 ^ μ), ∑ aIdx : Fin Δ,
            (Finset.univ.filter fun ch : Fin (Option.elim (actInc v aIdx) 0 fun pr =>
                edgeWidthAt pr.1 pr.2 (natToBits x.1) / u) =>
              x ∈ S_x ∧ (actInc v aIdx).isSome ∧ unitOutTerm idx v (natToBits x.1) aIdx ch.1 = j).card by
        have hsf : (∑ x ∈ S_x, ∑ aIdx : Fin Δ,
              (Finset.univ.filter fun ch : Fin (Option.elim (actInc v aIdx) 0 fun pr =>
                  edgeWidthAt pr.1 pr.2 (natToBits x.1) / u) =>
                (actInc v aIdx).isSome ∧ unitOutTerm idx v (natToBits x.1) aIdx ch.1 = j).card) =
            ∑ x : Fin (2 ^ μ), if x ∈ S_x then ∑ aIdx : Fin Δ,
              (Finset.univ.filter fun ch : Fin (Option.elim (actInc v aIdx) 0 fun pr =>
                  edgeWidthAt pr.1 pr.2 (natToBits x.1) / u) =>
                (actInc v aIdx).isSome ∧ unitOutTerm idx v (natToBits x.1) aIdx ch.1 = j).card
            else 0 := by
          rw [← Finset.sum_filter]; congr 1; ext x; simp
        rw [hsf]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ S_x
        · rw [if_pos hx]; refine Finset.sum_congr rfl fun aIdx _ => ?_
          congr 1; ext ch; simp [hx]
        · rw [if_neg hx]; symm; exact Finset.sum_eq_zero fun aIdx _ => by simp [hx]]
      have hsig1 : ∀ x : Fin (2 ^ μ),
          (∑ aIdx : Fin Δ,
            (Finset.univ.filter fun ch : Fin (Option.elim (actInc v aIdx) 0 fun pr =>
                edgeWidthAt pr.1 pr.2 (natToBits x.1) / u) =>
              x ∈ S_x ∧ (actInc v aIdx).isSome ∧ unitOutTerm idx v (natToBits x.1) aIdx ch.1 = j).card) =
          (Finset.univ.sigma fun aIdx : Fin Δ =>
            Finset.univ.filter fun ch : Fin (Option.elim (actInc v aIdx) 0 fun pr =>
                edgeWidthAt pr.1 pr.2 (natToBits x.1) / u) =>
              x ∈ S_x ∧ (actInc v aIdx).isSome ∧ unitOutTerm idx v (natToBits x.1) aIdx ch.1 = j).card :=
        fun x => (Finset.card_sigma _ _).symm
      simp_rw [hsig1]
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun a _ => ⟨a.1, a.2.1, a.2.2⟩) ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      · intro a₁ _ a₂ _ h
        rcases a₁ with ⟨x₁, a₁', ch₁⟩; rcases a₂ with ⟨x₂, a₂', ch₂⟩
        dsimp only at h; injection h with hx hrest; subst hx
        have hrest' := eq_of_heq hrest
        injection hrest' with ha hch; subst ha; have := eq_of_heq hch; subst this; rfl
      · intro b hb
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        refine ⟨⟨b.1, ⟨b.2.1, b.2.2⟩⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
        exact hb
    rw [hcard_eq]
    by_cases hT : T.Nonempty
    · -- Every element of `T` maps to the SAME `(aIdx, subC, t)` and injects into `Fin C_out` via `rk % C_out`!
      let rkOf : (Σ (x : Fin (2 ^ μ)) (aIdx : Fin Δ),
          Fin (Option.elim (actInc v aIdx) 0 fun pr => edgeWidthAt pr.1 pr.2 (natToBits x.1) / u)) → Fin C_out :=
        fun t =>
          let rk := Option.elim (actInc v t.2.1) 0 fun pr =>
            unitRank idx pr.1 (if pr.2 then xorVec (natToBits t.1.1) (shift pr.1) else natToBits t.1.1) t.2.2.1
          ⟨rk % C_out, Nat.mod_lt _ (Nat.succ_pos _)⟩
      have hinj : Set.InjOn rkOf ↑T := by
        intro t₁ ht₁ t₂ ht₂ hrk_eq
        have hp₁ := (Finset.mem_filter.mp ht₁).2
        have hp₂ := (Finset.mem_filter.mp ht₂).2
        rcases Option.isSome_iff_exists.mp hp₁.2.1 with ⟨pr₁, hpr₁⟩
        rcases Option.isSome_iff_exists.mp hp₂.2.1 with ⟨pr₂, hpr₂⟩
        have hx₁_p := (Finset.mem_filter.mp hp₁.1).2.2
        have hx₂_p := (Finset.mem_filter.mp hp₂.1).2.2
        have hnb₁ : isBadNat idx v (θVal idx (bitsToNat (natToBits (n := μ) t₁.1.1)) >>> eV v) = false := by
          rw [bitsToNat_natToBits t₁.1.2, hx₁_p]; exact hnb
        have hnb₂ : isBadNat idx v (θVal idx (bitsToNat (natToBits (n := μ) t₂.1.1)) >>> eV v) = false := by
          rw [bitsToNat_natToBits t₂.1.2, hx₂_p]; exact hnb
        have hopt_val : ∀ (o : Option (Fin E × Bool)) (pr : Fin E × Bool) (f : Fin E × Bool → ℕ),
            o = some pr → Option.elim o 0 f = f pr := fun o pr f h => by subst h; rfl
        have hch₁ : t₁.2.2.1 < edgeWidthAt pr₁.1 pr₁.2 (natToBits t₁.1.1) / u :=
          Nat.lt_of_lt_of_eq t₁.2.2.2 (hopt_val (actInc v t₁.2.1) pr₁
            (fun pr => edgeWidthAt pr.1 pr.2 (natToBits t₁.1.1) / u) hpr₁)
        have hch₂ : t₂.2.2.1 < edgeWidthAt pr₂.1 pr₂.2 (natToBits t₂.1.1) / u :=
          Nat.lt_of_lt_of_eq t₂.2.2.2 (hopt_val (actInc v t₂.2.1) pr₂
            (fun pr => edgeWidthAt pr.1 pr.2 (natToBits t₂.1.1) / u) hpr₂)
        have ho₁ := hout_nonov idx v (natToBits t₁.1.1) t₁.2.1 pr₁ t₁.2.2.1 hv hnb₁ hpr₁ hch₁
        have ho₂ := hout_nonov idx v (natToBits t₂.1.1) t₂.2.1 pr₂ t₂.2.2.1 hv hnb₂ hpr₂ hch₂
        have hj_eq : contactOff v t₁.2.1 ((θVal idx (bitsToNat (natToBits (n := μ) t₁.1.1)) >>> eMinEdge pr₁.1) % 2 ^ (eV v - eMinEdge pr₁.1)) +
            unitRank idx pr₁.1 (if pr₁.2 then xorVec (natToBits t₁.1.1) (shift pr₁.1) else natToBits t₁.1.1) t₁.2.2.1 / C_out =
            contactOff v t₂.2.1 ((θVal idx (bitsToNat (natToBits (n := μ) t₂.1.1)) >>> eMinEdge pr₂.1) % 2 ^ (eV v - eMinEdge pr₂.1)) +
            unitRank idx pr₂.1 (if pr₂.2 then xorVec (natToBits t₂.1.1) (shift pr₂.1) else natToBits t₂.1.1) t₂.2.2.1 / C_out := by
          rw [← ho₁.2.1, ← ho₂.2.1, hp₁.2.2, hp₂.2.2]
        have hs₁_lt := Nat.mod_lt (θVal idx (bitsToNat (natToBits (n := μ) t₁.1.1)) >>> eMinEdge pr₁.1) (Nat.two_pow_pos (eV v - eMinEdge pr₁.1))
        have hs₂_lt := Nat.mod_lt (θVal idx (bitsToNat (natToBits (n := μ) t₂.1.1)) >>> eMinEdge pr₂.1) (Nat.two_pow_pos (eV v - eMinEdge pr₂.1))
        have has_eq : t₁.2.1 = t₂.2.1 ∧
            (θVal idx (bitsToNat (natToBits (n := μ) t₁.1.1)) >>> eMinEdge pr₁.1) % 2 ^ (eV v - eMinEdge pr₁.1) =
            (θVal idx (bitsToNat (natToBits (n := μ) t₂.1.1)) >>> eMinEdge pr₂.1) % 2 ^ (eV v - eMinEdge pr₂.1) := by
          by_contra hne
          have hor : t₁.2.1 ≠ t₂.2.1 ∨ _ ≠ _ := not_and_or.mp hne
          exact hci.2 v t₁.2.1 t₂.2.1 pr₁ pr₂ _ _ hpr₁ hpr₂ hs₁_lt hs₂_lt hor _ _ ho₁.1 ho₂.1 hj_eq
        have ha_eq : t₁.2.1 = t₂.2.1 := has_eq.1
        have hpr_eq : pr₁ = pr₂ := by rw [← ha_eq, hpr₁] at hpr₂; exact Option.some.inj hpr₂
        subst hpr_eq
        have hdiv_eq : unitRank idx pr₁.1 (if pr₁.2 then xorVec (natToBits t₁.1.1) (shift pr₁.1) else natToBits t₁.1.1) t₁.2.2.1 / C_out =
            unitRank idx pr₁.1 (if pr₁.2 then xorVec (natToBits t₂.1.1) (shift pr₁.1) else natToBits t₂.1.1) t₂.2.2.1 / C_out := by
          have hco_eq : contactOff v t₁.2.1 ((θVal idx (bitsToNat (natToBits (n := μ) t₁.1.1)) >>> eMinEdge pr₁.1) % 2 ^ (eV v - eMinEdge pr₁.1)) =
              contactOff v t₂.2.1 ((θVal idx (bitsToNat (natToBits (n := μ) t₂.1.1)) >>> eMinEdge pr₁.1) % 2 ^ (eV v - eMinEdge pr₁.1)) := by
            rw [ha_eq, has_eq.2]
          omega
        have hmod_eq : unitRank idx pr₁.1 (if pr₁.2 then xorVec (natToBits t₁.1.1) (shift pr₁.1) else natToBits t₁.1.1) t₁.2.2.1 % C_out =
            unitRank idx pr₁.1 (if pr₁.2 then xorVec (natToBits t₂.1.1) (shift pr₁.1) else natToBits t₂.1.1) t₂.2.2.1 % C_out := by
          have hval := congrArg Fin.val hrk_eq
          dsimp only [rkOf] at hval
          have hL := hopt_val (actInc v t₁.2.1) pr₁
            (fun pr => unitRank idx pr.1 (if pr.2 then xorVec (natToBits t₁.1.1) (shift pr.1) else natToBits t₁.1.1) t₁.2.2.1)
            hpr₁
          have hR := hopt_val (actInc v t₂.2.1) pr₁
            (fun pr => unitRank idx pr.1 (if pr.2 then xorVec (natToBits t₂.1.1) (shift pr.1) else natToBits t₂.1.1) t₂.2.2.1)
            hpr₂
          rw [hL, hR] at hval; exact hval
        have hrk_val_eq : unitRank idx pr₁.1 (if pr₁.2 then xorVec (natToBits t₁.1.1) (shift pr₁.1) else natToBits t₁.1.1) t₁.2.2.1 =
            unitRank idx pr₁.1 (if pr₁.2 then xorVec (natToBits t₂.1.1) (shift pr₁.1) else natToBits t₂.1.1) t₂.2.2.1 := by
          have h1 := Nat.div_add_mod (unitRank idx pr₁.1 (if pr₁.2 then xorVec (natToBits t₁.1.1) (shift pr₁.1) else natToBits t₁.1.1) t₁.2.2.1) C_out
          have h2 := Nat.div_add_mod (unitRank idx pr₁.1 (if pr₁.2 then xorVec (natToBits t₂.1.1) (shift pr₁.1) else natToBits t₂.1.1) t₂.2.2.1) C_out
          rw [hdiv_eq, hmod_eq] at h1; rw [← h1, h2]
        -- Show both have the same contact `c`
        have hd_le : eMinEdge pr₁.1 ≤ eV v := by
          have h1 := (hactInc_iff v hv pr₁.1 pr₁.2).mpr ⟨t₁.2.1, hpr₁⟩
          dsimp only [eMinEdge]
          cases h2 : pr₁.2
          · rw [h2] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1; rw [h1.2]; exact min_le_left _ _
          · rw [h2] at h1; simp only [↓reduceIte] at h1; rw [h1.2]; exact min_le_right _ _
        have hsh_eq : θVal idx t₁.1.1 >>> eMinEdge pr₁.1 = θVal idx t₂.1.1 >>> eMinEdge pr₁.1 := by
          have hlo := has_eq.2
          rw [bitsToNat_natToBits t₁.1.2, bitsToNat_natToBits t₂.1.2] at hlo
          have hhi : (θVal idx t₁.1.1 >>> eMinEdge pr₁.1) >>> (eV v - eMinEdge pr₁.1) =
              (θVal idx t₂.1.1 >>> eMinEdge pr₁.1) >>> (eV v - eMinEdge pr₁.1) := by
            rw [← Nat.shiftRight_add, ← Nat.shiftRight_add, Nat.add_sub_of_le hd_le, hx₁_p, hx₂_p]
          have h1 := Nat.div_add_mod (θVal idx t₁.1.1 >>> eMinEdge pr₁.1) (2 ^ (eV v - eMinEdge pr₁.1))
          have h2 := Nat.div_add_mod (θVal idx t₂.1.1 >>> eMinEdge pr₁.1) (2 ^ (eV v - eMinEdge pr₁.1))
          rw [← Nat.shiftRight_eq_div_pow] at h1 h2
          rw [hhi, hlo] at h1; rw [← h1, h2]
        have hc_eq : θVal idx (bitsToNat (if pr₁.2 then xorVec (natToBits t₁.1.1) (shift pr₁.1) else natToBits t₁.1.1)) >>> eMinEdge pr₁.1 =
            θVal idx (bitsToNat (if pr₁.2 then xorVec (natToBits t₂.1.1) (shift pr₁.1) else natToBits t₂.1.1)) >>> eMinEdge pr₁.1 := by
          cases pr₁.2
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [bitsToNat_natToBits t₁.1.2, bitsToNat_natToBits t₂.1.2, hsh_eq]
          · simp only [↓reduceIte]
            have h1 := hθ_xor idx t₁.1 ⟨bitsToNat (shift pr₁.1), bitsToNat_lt _⟩
            have h2 := hθ_xor idx t₂.1 ⟨bitsToNat (shift pr₁.1), bitsToNat_lt _⟩
            dsimp only at h1 h2
            rw [bitsToNat_xorVec, bitsToNat_xorVec,
                bitsToNat_natToBits t₁.1.2, bitsToNat_natToBits t₂.1.2,
                h1, h2, shiftRight_xor_eq, shiftRight_xor_eq, hsh_eq]
        have hch₁' : t₁.2.2.1 < width pr₁.1 (if pr₁.2 then xorVec (natToBits t₁.1.1) (shift pr₁.1) else natToBits t₁.1.1) / u := by
          cases h2 : pr₁.2 <;> simp [edgeWidthAt, h2] at hch₁ ⊢ <;> exact hch₁
        have hch₂' : t₂.2.2.1 < width pr₁.1 (if pr₁.2 then xorVec (natToBits t₂.1.1) (shift pr₁.1) else natToBits t₂.1.1) / u := by
          cases h2 : pr₁.2 <;> simp [edgeWidthAt, h2] at hch₂ ⊢ <;> exact hch₂
        have ⟨hx_src_eq, hch_eq⟩ := (hur_all idx pr₁.1).1 _ _ t₁.2.2.1 t₂.2.2.1 hc_eq hch₁' hch₂' hrk_val_eq
        have hx_eq : t₁.1 = t₂.1 := by
          have hb_eq : natToBits (n := μ) t₁.1.1 = natToBits (n := μ) t₂.1.1 := by
            cases hpr2 : pr₁.2
            · rw [hpr2] at hx_src_eq; exact hx_src_eq
            · rw [hpr2] at hx_src_eq
              have hxor_inj : ∀ a b c : Bool, xor a c = xor b c → a = b := by decide
              funext i
              have hci' := congrFun hx_src_eq i
              simp only [↓reduceIte, xorVec] at hci'
              exact hxor_inj _ _ _ hci'
          exact Fin.ext (by rw [← bitsToNat_natToBits t₁.1.2,
            ← bitsToNat_natToBits t₂.1.2, hb_eq])
        rcases t₁ with ⟨x₁, a₁, c₁⟩; rcases t₂ with ⟨x₂, a₂, c₂⟩
        dsimp only at hx_eq ha_eq hch_eq
        subst hx_eq; subst ha_eq
        have : c₁ = c₂ := Fin.ext hch_eq
        subst this; rfl
      calc T.card = (T.image rkOf).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin C_out)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = C_out := by simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT]; exact Nat.zero_le _
  exact ⟨hbin_deal, ⟨hout_nonov, hout_cap, fun idx e => (hur_all idx e).1⟩⟩

private lemma reset_prep_partC
    (H E μ Δ B u S_scale numH y w₀ fExp : ℕ)
    (hu_pos : 1 ≤ u) (huB : u ≤ B) (hS : 1 ≤ S_scale)
    (hw0_pos : 1 ≤ w₀) (h2Y2w : 2 * (2 ^ y) ^ 2 * w₀ ≤ 2 ^ fExp)
    (hC_le : ((8 * 2 ^ fExp * B) / (2 ^ y * u) + 1) * u * 2 ^ y ≤ 9 * 2 ^ fExp * B)
    (isFrozen : Fin H → Bool) (src dst : Fin E → Fin H)
    (shift : Fin E → (Fin μ → Bool)) (width : Fin E → (Fin μ → Bool) → ℕ)
    (loadNat : Fin H → (Fin μ → Bool) → ℕ)
    (actInc : Fin H → Fin Δ → Option (Fin E × Bool))
    (θVal : Fin numH → ℕ → ℕ)
    (eV : Fin H → ℕ)
    (isBadNat : Fin numH → Fin H → ℕ → Bool)
    (hactInc_iff : ∀ v : Fin H, isFrozen v = false →
      ∀ (e : Fin E) (isDst : Bool),
        ((!isFrozen (src e) && !isFrozen (dst e)) = true ∧ (if isDst then dst e = v else src e = v)) ↔
          ∃ idx : Fin Δ, actInc v idx = some (e, isDst))
    (hactInc_inj : ∀ v idx₁ idx₂ p, actInc v idx₁ = some p → actInc v idx₂ = some p → idx₁ = idx₂)
    (hload_ge : ∀ v x, isFrozen v = false →
      S_scale * ((∑ e ∈ Finset.univ.filter (fun e => src e = v), width e x) +
                 (∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e (xorVec x (shift e)))) ≤
        loadNat v x)
    (termOf : Fin numH → Fin H → (Fin μ → Bool) → Fin (2 ^ y))
    (unitOutTerm : Fin numH → Fin H → (Fin μ → Bool) → Fin Δ → ℕ → Fin (2 ^ y))
    (hbin_deal : ∀ idx v (p : Fin (2 ^ (μ - eV v))) (a : Fin (2 ^ y)),
      isFrozen v = false → isBadNat idx v p.1 = false →
      (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
          (!isFrozen v && decide ((∑ e ∈ Finset.univ.filter (fun e => src e = v), width e (natToBits x.1)) +
            (∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e (xorVec (natToBits x.1) (shift e))) = 0)) = false ∧
          θVal idx x.1 >>> eV v = p.1 ∧
          termOf idx v (natToBits x.1) = a),
        loadNat v (natToBits x.1)) ≤ (3 * 2 ^ fExp / 2 ^ y) * S_scale * B)
    (hout_cap : ∀ idx v (p : Fin (2 ^ (μ - eV v))) (j : Fin (2 ^ y)),
      isFrozen v = false → isBadNat idx v p.1 = false →
      (∑ a : Fin (2 ^ y),
        ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
            (!isFrozen v && decide ((∑ e ∈ Finset.univ.filter (fun e => src e = v), width e (natToBits x.1)) +
              (∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e (xorVec (natToBits x.1) (shift e))) = 0)) = false ∧
            θVal idx x.1 >>> eV v = p.1 ∧
            termOf idx v (natToBits x.1) = a),
          ∑ aIdx : Fin Δ,
            Option.elim (actInc v aIdx) 0 fun pr =>
              (Finset.univ.filter fun ch : Fin ((if pr.2 then width pr.1 (xorVec (natToBits x.1) (shift pr.1)) else width pr.1 (natToBits x.1)) / u) =>
                unitOutTerm idx v (natToBits x.1) aIdx ch.1 = j).card) ≤
        (8 * 2 ^ fExp * B) / (2 ^ y * u) + 1) :
    let Y : ℕ := 2 ^ y
    let F : ℕ := 2 ^ fExp
    let L_slices : ℕ := (10 * F * B) / (Y * u * w₀) + 1
    let outWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
      ∑ e ∈ Finset.univ.filter (fun e => src e = v), width e x
    let inWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
      ∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e (xorVec x (shift e))
    let isZeroAct (v : Fin H) (x : Fin μ → Bool) : Bool :=
      !isFrozen v && decide (outWidth v x + inWidth v x = 0)
    let edgeWidthAt (e : Fin E) (isDst : Bool) (x : Fin μ → Bool) : ℕ :=
      if isDst then width e (xorVec x (shift e)) else width e x
    let unitsAToJ (idx : Fin numH) (v : Fin H) (p : ℕ) (a j : Fin Y) : ℕ :=
      ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
          isZeroAct v (natToBits x.1) = false ∧
          θVal idx x.1 >>> eV v = p ∧
          termOf idx v (natToBits x.1) = a),
        ∑ aIdx : Fin Δ,
          Option.elim (actInc v aIdx) 0 fun pr =>
            (Finset.univ.filter fun ch : Fin (edgeWidthAt pr.1 pr.2 (natToBits x.1) / u) =>
              unitOutTerm idx v (natToBits x.1) aIdx ch.1 = j).card
    let matM (idx : Fin numH) (v : Fin H) (p : ℕ) (a j : Fin Y) : ℕ :=
      (unitsAToJ idx v p a j + w₀ - 1) / w₀
    let bvnPad (Y L : ℕ) (M : Fin Y → Fin Y → ℕ) : Fin Y → Fin Y → ℕ :=
      Fin.foldl Y (fun R a =>
        Fin.foldl Y (fun R' j =>
          let rSum := ∑ j' : Fin Y, R' a j'
          let cSum := ∑ a' : Fin Y, R' a' j
          let add := min (L - rSum) (L - cSum)
          fun a' j' => if a' = a ∧ j' = j then R' a' j' + add else R' a' j') R) M
    let bvnDecodePerm (Y : ℕ) (hY : 0 < Y) (code : ℕ) (a : Fin Y) : Fin Y :=
      ⟨(code / Y ^ a.1) % Y, Nat.mod_lt _ hY⟩
    let bvnIsValidPerm (Y : ℕ) (hY : 0 < Y) (R : Fin Y → Fin Y → ℕ) (code : ℕ) : Bool :=
      (List.finRange Y).all fun a =>
        decide (0 < R a (bvnDecodePerm Y hY code a)) &&
        (List.finRange Y).all fun a' =>
          decide (a = a' ∨ bvnDecodePerm Y hY code a ≠ bvnDecodePerm Y hY code a')
    let bvnFirstCode (Y : ℕ) (hY : 0 < Y) (R : Fin Y → Fin Y → ℕ) : ℕ :=
      ((List.range (Y ^ Y)).find? (bvnIsValidPerm Y hY R)).getD 0
    let bvnStep (Y : ℕ) (hY : 0 < Y) (R : Fin Y → Fin Y → ℕ) :
        (Fin Y → Fin Y) × (Fin Y → Fin Y → ℕ) :=
      let f := bvnDecodePerm Y hY (bvnFirstCode Y hY R)
      (f, fun a j => if f a = j then R a j - 1 else R a j)
    let bvnDecomp (Y : ℕ) (hY : 0 < Y) (L : ℕ) (M : Fin Y → Fin Y → ℕ) (l : Fin L) :
        Fin Y → Fin Y :=
      (bvnStep Y hY (Nat.iterate (fun R => (bvnStep Y hY R).2) l.1 (bvnPad Y L M))).1
    let bvnPerm (idx : Fin numH) (v : Fin H) (p : ℕ) (l : Fin L_slices) : Fin Y → Fin Y :=
      bvnDecomp Y (Nat.two_pow_pos y) L_slices (matM idx v p) l
    ∀ idx v (p : Fin (2 ^ (μ - eV v))),
      isFrozen v = false → isBadNat idx v p.1 = false →
      (∀ a : Fin Y, ∑ j : Fin Y, matM idx v p.1 a j ≤ L_slices) ∧
      (∀ j : Fin Y, ∑ a : Fin Y, matM idx v p.1 a j ≤ L_slices) ∧
      (∀ l : Fin L_slices, Function.Bijective (bvnPerm idx v p.1 l)) ∧
      (∀ a j : Fin Y,
        unitsAToJ idx v p.1 a j ≤
          (Finset.univ.filter fun l : Fin L_slices => bvnPerm idx v p.1 l a = j).card * w₀) := by
  intro Y F L_slices outWidth inWidth isZeroAct edgeWidthAt unitsAToJ matM
    bvnPad bvnDecodePerm bvnIsValidPerm bvnFirstCode bvnStep bvnDecomp bvnPerm
    idx v p hv hnb
  let C_out : ℕ := (8 * F * B) / (Y * u) + 1
  have hY_le_F : Y ≤ F := by
    dsimp only [Y, F]
    have h1 : 2 ^ y ≤ (2 ^ y) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
    have h2 : (2 ^ y) ^ 2 ≤ 2 * (2 ^ y) ^ 2 * w₀ := by nlinarith
    exact le_trans (le_trans h1 h2) h2Y2w
  have hY_dvd_F : Y ∣ F :=
    Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hY_le_F)
  have hY_le_L : Y ≤ (F * B) / (Y * u * w₀) := by
    refine (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos y) hu_pos) hw0_pos)).mpr ?_
    calc Y * (Y * u * w₀) = (Y ^ 2 * w₀) * u := by ring
      _ ≤ F * B := Nat.mul_le_mul (by dsimp only [Y, F]; exact le_trans (by nlinarith) h2Y2w) huB
  have hrow : ∀ a : Fin Y, ∑ j : Fin Y, matM idx v p.1 a j ≤ L_slices := by
    intro a
    set S_a := Finset.univ.filter (fun x : Fin (2 ^ μ) =>
      isZeroAct v (natToBits x.1) = false ∧ θVal idx x.1 >>> eV v = p.1 ∧
      termOf idx v (natToBits x.1) = a)
    have hsum_j : (∑ j : Fin Y, unitsAToJ idx v p.1 a j) =
        ∑ x ∈ S_a, ∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) 0 fun pr =>
          edgeWidthAt pr.1 pr.2 (natToBits x.1) / u := by
      dsimp only [unitsAToJ]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun aIdx _ => ?_
      cases actInc v aIdx with
      | none => simp
      | some pr =>
        dsimp only [Option.elim]
        have := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := (Finset.univ : Finset (Fin Y)))
          (f := fun ch : Fin (edgeWidthAt pr.1 pr.2 (natToBits x.1) / u) =>
            unitOutTerm idx v (natToBits x.1) aIdx ch.1)
          (fun _ _ => Finset.mem_univ _)
        simpa using this.symm
    have hsum_units_le : (∑ j : Fin Y, unitsAToJ idx v p.1 a j) ≤ (3 * F * B) / (Y * u) := by
      rw [hsum_j]
      exact sum_units_active_le hu_pos hS (Nat.two_pow_pos y) hY_dvd_F
        isFrozen src dst shift width loadNat actInc hactInc_iff hactInc_inj hload_ge
        v hv S_a (hbin_deal idx v p a hv hnb)
    have hmat_le : ∑ j : Fin Y, matM idx v p.1 a j ≤ (∑ j : Fin Y, unitsAToJ idx v p.1 a j) / w₀ + Y := by
      have h1 : ∀ j : Fin Y, matM idx v p.1 a j ≤ unitsAToJ idx v p.1 a j / w₀ + 1 := fun j => by
        dsimp only [matM]
        have : unitsAToJ idx v p.1 a j + w₀ - 1 ≤ unitsAToJ idx v p.1 a j + w₀ := by omega
        calc (unitsAToJ idx v p.1 a j + w₀ - 1) / w₀
            ≤ (unitsAToJ idx v p.1 a j + w₀) / w₀ := Nat.div_le_div_right this
          _ = unitsAToJ idx v p.1 a j / w₀ + 1 := Nat.add_div_right _ hw0_pos
      have h2 : ∑ j : Fin Y, (unitsAToJ idx v p.1 a j / w₀) ≤ (∑ j : Fin Y, unitsAToJ idx v p.1 a j) / w₀ := by
        refine (Nat.le_div_iff_mul_le hw0_pos).mpr ?_
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ => Nat.div_mul_le_self _ _
      calc ∑ j : Fin Y, matM idx v p.1 a j
          ≤ ∑ j : Fin Y, (unitsAToJ idx v p.1 a j / w₀ + 1) := Finset.sum_le_sum fun j _ => h1 j
        _ = (∑ j : Fin Y, unitsAToJ idx v p.1 a j / w₀) + Y := by rw [Finset.sum_add_distrib]; simp
        _ ≤ (∑ j : Fin Y, unitsAToJ idx v p.1 a j) / w₀ + Y := Nat.add_le_add_right h2 Y
    have hdiv_le : (∑ j : Fin Y, unitsAToJ idx v p.1 a j) / w₀ ≤ (3 * F * B) / (Y * u * w₀) := by
      rw [← Nat.div_div_eq_div_mul]; exact Nat.div_le_div_right hsum_units_le
    have hadd_div : (3 * F * B) / (Y * u * w₀) + (F * B) / (Y * u * w₀) ≤ (4 * F * B) / (Y * u * w₀) := by
      refine (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos y) hu_pos) hw0_pos)).mpr ?_
      rw [add_mul]
      have h1 := Nat.div_mul_le_self (3 * F * B) (Y * u * w₀)
      have h2 := Nat.div_mul_le_self (F * B) (Y * u * w₀)
      dsimp only [Y, F] at h1 h2 ⊢; linarith
    have h4_le_10 : (4 * F * B) / (Y * u * w₀) ≤ (10 * F * B) / (Y * u * w₀) :=
      Nat.div_le_div_right (Nat.mul_le_mul_right B (Nat.mul_le_mul_right F (by omega)))
    dsimp only [L_slices]; omega
  have hcol : ∀ j : Fin Y, ∑ a : Fin Y, matM idx v p.1 a j ≤ L_slices := by
    intro j
    have hmat_le : ∑ a : Fin Y, matM idx v p.1 a j ≤ (∑ a : Fin Y, unitsAToJ idx v p.1 a j) / w₀ + Y := by
      have h1 : ∀ a : Fin Y, matM idx v p.1 a j ≤ unitsAToJ idx v p.1 a j / w₀ + 1 := fun a => by
        dsimp only [matM]
        have : unitsAToJ idx v p.1 a j + w₀ - 1 ≤ unitsAToJ idx v p.1 a j + w₀ := by omega
        calc (unitsAToJ idx v p.1 a j + w₀ - 1) / w₀
            ≤ (unitsAToJ idx v p.1 a j + w₀) / w₀ := Nat.div_le_div_right this
          _ = unitsAToJ idx v p.1 a j / w₀ + 1 := Nat.add_div_right _ hw0_pos
      have h2 : ∑ a : Fin Y, (unitsAToJ idx v p.1 a j / w₀) ≤ (∑ a : Fin Y, unitsAToJ idx v p.1 a j) / w₀ := by
        refine (Nat.le_div_iff_mul_le hw0_pos).mpr ?_
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun a _ => Nat.div_mul_le_self _ _
      calc ∑ a : Fin Y, matM idx v p.1 a j
          ≤ ∑ a : Fin Y, (unitsAToJ idx v p.1 a j / w₀ + 1) := Finset.sum_le_sum fun a _ => h1 a
        _ = (∑ a : Fin Y, unitsAToJ idx v p.1 a j / w₀) + Y := by rw [Finset.sum_add_distrib]; simp
        _ ≤ (∑ a : Fin Y, unitsAToJ idx v p.1 a j) / w₀ + Y := Nat.add_le_add_right h2 Y
    have hCout_le : C_out ≤ (9 * F * B) / (Y * u) := by
      refine (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.two_pow_pos y) hu_pos)).mpr ?_
      calc C_out * (Y * u) = C_out * u * Y := by ring
        _ ≤ 9 * F * B := hC_le
    have hdiv_le : (∑ a : Fin Y, unitsAToJ idx v p.1 a j) / w₀ ≤ (9 * F * B) / (Y * u * w₀) := by
      rw [← Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_right (le_trans (hout_cap idx v p j hv hnb) hCout_le)
    have hadd_div : (9 * F * B) / (Y * u * w₀) + (F * B) / (Y * u * w₀) ≤ (10 * F * B) / (Y * u * w₀) := by
      refine (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos y) hu_pos) hw0_pos)).mpr ?_
      rw [add_mul]
      have h1 := Nat.div_mul_le_self (9 * F * B) (Y * u * w₀)
      have h2 := Nat.div_mul_le_self (F * B) (Y * u * w₀)
      dsimp only [Y, F] at h1 h2 ⊢; linarith
    dsimp only [L_slices]; omega
  have hbvn := SimpleOmega94.halving_colonies_and_bases.2.2.2.1 Y L_slices (Nat.two_pow_pos y)
    (matM idx v p.1) hrow hcol
  refine ⟨hrow, hcol, hbvn.1, fun a j => ?_⟩
  have h1 := hbvn.2 a j
  have h2 : unitsAToJ idx v p.1 a j ≤ matM idx v p.1 a j * w₀ := by
    dsimp only [matM]
    have hlt := Nat.lt_mul_div_succ (unitsAToJ idx v p.1 a j + w₀ - 1) hw0_pos
    rw [mul_comm w₀, Nat.add_mul, one_mul] at hlt
    omega
  exact le_trans h2 (Nat.mul_le_mul_right w₀ h1)

private lemma reset_prep_combine
    (H E μ ϱ Δ D_full B u S_scale numH s_c K_1 y w₀ W_det fExp : ℕ) (σ : ℝ)
    (hΔ : 1 ≤ Δ) (hϱ : 1 ≤ ϱ) (hϱμ : ϱ ≤ μ) (hΔD : Δ ≤ D_full)
    (hu_pos : 1 ≤ u) (huB : u ≤ B) (hS : 1 ≤ S_scale) (hnumH_ge : 1 ≤ numH)
    (hs_c : s_c = 64 * Nat.clog 2 (2 * Δ)) (hK1_eq : K_1 = Δ * 2 ^ (s_c / 2))
    (hY_ge : 16 * K_1 + 2 ≤ 2 ^ y) (hw0_pos : 1 ≤ w₀)
    (hY_dvd_2F : 2 ^ y ∣ 2 * 2 ^ fExp) (h2Y2w : 2 * (2 ^ y) ^ 2 * w₀ ≤ 2 ^ fExp)
    (hf_pos : 1 ≤ fExp) (hf_le : fExp ≤ ϱ)
    (hC_le : ((8 * 2 ^ fExp * B) / (2 ^ y * u) + 1) * u * 2 ^ y ≤ 9 * 2 ^ fExp * B)
    (hrpow_le : (W_det : ℝ) * (3 / ((2 ^ fExp : ℕ) : ℝ) + 368 * (((2 ^ fExp : ℕ) : ℝ) ^ (-(7 : ℝ) / 8)) +
      6 * ((K_1 : ℝ) ^ 2) / ((2 ^ fExp : ℕ) : ℝ)) ≤ 1)
    (hσ_cb : (((2 ^ fExp * H * 2 ^ μ : ℕ) : ℝ) * (B : ℝ)) / ((2 ^ ϱ : ℕ) : ℝ) ≤ σ)
    (isFrozen : Fin H → Bool) (src dst : Fin E → Fin H)
    (shift : Fin E → (Fin μ → Bool)) (width : Fin E → (Fin μ → Bool) → ℕ)
    (loadNat : Fin H → (Fin μ → Bool) → ℕ)
    (actInc : Fin H → Fin Δ → Option (Fin E × Bool))
    (tethInc : Fin H → Fin D_full → Option (Fin E × Bool))
    (θVal : Fin numH → ℕ → ℕ)
    (hθ_lt : ∀ (idx : Fin numH) (x : Fin (2 ^ μ)), θVal idx x.1 < 2 ^ μ)
    (hθ_xor : ∀ (idx : Fin numH) (x y : Fin (2 ^ μ)),
      θVal idx (x.1 ^^^ y.1) = θVal idx x.1 ^^^ θVal idx y.1)
    (hθ_bij : ∀ idx : Fin numH,
      Function.Bijective fun x : Fin (2 ^ μ) =>
        (⟨θVal idx x.1 % 2 ^ μ, Nat.mod_lt _ (Nat.two_pow_pos μ)⟩ : Fin (2 ^ μ)))
    (hθ_mix : ∀ (g : Fin (2 ^ μ) → ℝ) (k : ℕ), μ - ϱ ≤ k → k < μ →
      (∑ idx : Fin numH,
        ∑ y : Fin (2 ^ k),
          ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal idx x.1 >>> (μ - k) = y.1), g x) -
            ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), g x) ^ 2) / (numH : ℝ) ≤
        (1 + (2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2 ∧
      (∑ idx : Fin numH,
        ∑ y : Fin (2 ^ k),
          ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal idx x.1 >>> (μ - k) = y.1),
            ∑ x' ∈ (Finset.univ.filter (fun x' : Fin (2 ^ μ) => θVal idx x'.1 >>> (μ - k) = y.1)).erase x,
              g x * g x') / (numH : ℝ) ≤
        ((2 ^ k : ℝ)⁻¹) * (∑ x : Fin (2 ^ μ), g x) ^ 2 +
          ((2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2)
    (hnoFF : ∀ e : Fin E, ¬(isFrozen (src e) = true ∧ isFrozen (dst e) = true))
    (hactInc_iff : ∀ v : Fin H, isFrozen v = false →
      ∀ (e : Fin E) (isDst : Bool),
        ((!isFrozen (src e) && !isFrozen (dst e)) = true ∧ (if isDst then dst e = v else src e = v)) ↔
          ∃ idx : Fin Δ, actInc v idx = some (e, isDst))
    (hactInc_inj : ∀ v idx₁ idx₂ p, actInc v idx₁ = some p → actInc v idx₂ = some p → idx₁ = idx₂)
    (htethInc_iff : ∀ v : Fin H,
      ∀ (e : Fin E) (isDst : Bool),
        ((isFrozen (src e) != isFrozen (dst e)) = true ∧ (if isDst then dst e = v else src e = v)) ↔
          ∃ idx : Fin D_full, tethInc v idx = some (e, isDst))
    (hact_dvd : ∀ e x, (!isFrozen (src e) && !isFrozen (dst e)) = true → u ∣ width e x)
    (hload_le : ∀ v x, loadNat v x ≤ S_scale * B)
    (hload_ge : ∀ v x, isFrozen v = false →
      S_scale * ((∑ e ∈ Finset.univ.filter (fun e => src e = v), width e x) +
                 (∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e (xorVec x (shift e)))) ≤
        loadNat v x) :
    let xorV {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool := fun i => xor (x i) (y i)
    let natB {n : ℕ} (m : ℕ) : Fin n → Bool := fun i => Nat.testBit m i.1
    let K_rc' (sMax : ℕ) : ℕ := sMax + 1 + 2 ^ (sMax + 1)
    let applyRC (ϱ sMax j₁ p₁ τ_lo rc : ℕ) : Option (ℕ × ℕ) :=
      if rc ≤ sMax then
        if rc ≤ j₁ then some (j₁ - rc, (p₁ ^^^ (τ_lo >>> (ϱ - j₁))) >>> rc) else none
      else
        let m := rc - (sMax + 1) + 2
        let d := Nat.log 2 m
        let q := m - 2 ^ d
        if 1 ≤ d ∧ d ≤ sMax ∧ j₁ + d ≤ ϱ then
          let j₂ := j₁ + d
          some (j₂, ((p₁ <<< d) ^^^ q) ^^^ (τ_lo >>> (ϱ - j₂)))
        else none
    let relCode' (ϱ sMax j₁ j₂ p₂ τ_lo : ℕ) : ℕ :=
      if j₂ ≤ j₁ then j₁ - j₂
      else
        let d := j₂ - j₁
        let q := (p₂ ^^^ (τ_lo >>> (ϱ - j₂))) % 2 ^ d
        (sMax + 1) + (2 ^ d + q - 2)
    let Y : ℕ := 2 ^ y
    let F : ℕ := 2 ^ fExp
    let r : ℕ := 2 ^ ϱ
    let s_teth : ℕ := 64 * Nat.clog 2 (4 * D_full)
    let isActEdge : Fin E → Bool := fun e => !isFrozen (src e) && !isFrozen (dst e)
    let isTether : Fin E → Bool := fun e => isFrozen (src e) != isFrozen (dst e)
    let stepOf : Fin E → ℕ := fun e => if isTether e then s_teth else s_c
    let outWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
      ∑ e ∈ Finset.univ.filter (fun e => src e = v), width e x
    let inWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
      ∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e (xorV x (shift e))
    let M_real : ℝ :=
      (∑ v : Fin H, ∑ x : Fin μ → Bool, (loadNat v x : ℝ)) / (S_scale : ℝ)
    let baseExpInitNat (v : Fin H) : ℕ :=
      let sumL := ∑ x : Fin (2 ^ μ), loadNat v (natB x.1)
      ((List.range (ϱ + 1)).reverse.find? fun e =>
        decide (fExp ≤ e ∧ 2 ^ e * sumL ≤ F * S_scale * B * 2 ^ μ)).getD fExp
    let baseExpStepNat (eCur : Fin H → ℕ) (v : Fin H) : ℕ :=
      let s1 := (Finset.univ.filter fun e : Fin E => src e = v).fold min (eCur v)
        (fun e => eCur (dst e) + stepOf e / 2)
      (Finset.univ.filter fun e : Fin E => dst e = v).fold min s1
        (fun e => eCur (src e) + stepOf e / 2)
    let eV : Fin H → ℕ := Nat.iterate baseExpStepNat (ϱ + 1) baseExpInitNat
    let sV (v : Fin H) : ℕ := 2 ^ eV v
    let jV (v : Fin H) : ℕ := ϱ - eV v
    let subLoadNat (idx : Fin numH) (v : Fin H) (j p : ℕ) : ℕ :=
      ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal idx x.1 >>> (ϱ - j) = p),
        loadNat v (natB x.1)
    let baseMarkTableNat (idx : Fin numH) : ℕ → ℕ → Fin H → ℕ → Bool :=
      Nat.rec
        (fun _ v p => decide (subLoadNat idx v ϱ p > 2 * F * S_scale * B))
        (fun rem prev r' v p =>
          if r' ≤ rem then prev r' v p
          else
            let j := ϱ - (rem + 1)
            decide (subLoadNat idx v j p > 2 * F * S_scale * B) ||
            prev rem v (2 * p) || prev rem v (2 * p + 1) ||
            (List.finRange E).any fun e =>
              let s := stepOf e
              if 1 ≤ s ∧ s ≤ rem + 1 then
                let τs := θVal idx (bitsToNat (shift e)) >>> (ϱ - (j + s))
                (List.range (2 ^ s)).any fun q =>
                  let p' := ((p <<< s) ^^^ q) ^^^ τs
                  (decide (src e = v) && prev (rem + 1 - s) (dst e) p') ||
                  (decide (dst e = v) && prev (rem + 1 - s) (src e) p')
              else false)
    let baseMarkNat (idx : Fin numH) (v : Fin H) (j p : ℕ) : Bool :=
      baseMarkTableNat idx ϱ (ϱ - j) v p
    let jUnm (idx : Fin numH) (v : Fin H) (x : Fin μ → Bool) : ℕ :=
      ((List.range (ϱ + 1)).find? fun j =>
        decide (jV v ≤ j) && !baseMarkNat idx v j (θVal idx (bitsToNat x) >>> (ϱ - j))).getD ϱ
    let eMinEdge (e : Fin E) : ℕ := min (eV (src e)) (eV (dst e))
    let sumWEdge (e : Fin E) : ℕ :=
      ∑ x : Fin (2 ^ μ), if isActEdge e then width e (natB x.1) else 0
    let numCap (e : Fin E) : ℕ :=
      sumWEdge e * K_1 + 2 ^ (μ - eMinEdge e) * F * B
    let denCap (e : Fin E) : ℕ :=
      2 ^ (μ - eMinEdge e) * K_1
    let qOfEdge (e : Fin E) : ℕ :=
      (numCap e * Y + denCap e * (8 * F * B) - 1) / (denCap e * (8 * F * B))
    let contactLoadNat (idx : Fin numH) (e : Fin E) (c : ℕ) : ℕ :=
      ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal idx x.1 >>> eMinEdge e = c),
        if isActEdge e then width e (natB x.1) else 0
    let contactOverNat (idx : Fin numH) (e : Fin E) (c : ℕ) : Bool :=
      decide (contactLoadNat idx e c * denCap e > numCap e)
    let isBadNat (idx : Fin numH) (v : Fin H) (p : ℕ) : Bool :=
      baseMarkNat idx v (jV v) p ||
      (!isFrozen v &&
        (List.finRange Δ).any fun aIdx =>
          Option.elim (actInc v aIdx) false fun pr =>
            let e := pr.1; let isDst := pr.2
            let d := eV v - eMinEdge e
            let τc := θVal idx (bitsToNat (shift e)) >>> eMinEdge e
            (List.range (2 ^ d)).any fun subC =>
              let c := if isDst then ((p <<< d) ^^^ subC) ^^^ τc else (p <<< d) ^^^ subC
              contactOverNat idx e c)
    let badLoadNat (idx : Fin numH) : ℕ :=
      ∑ v : Fin H, ∑ p : Fin (2 ^ (μ - eV v)),
        if isBadNat idx v p.1 then subLoadNat idx v (jV v) p.1 else 0
    let C_out : ℕ := (8 * F * B) / (Y * u) + 1
    let L_slices : ℕ := (10 * F * B) / (Y * u * w₀) + 1
    let contactOff (v : Fin H) (aIdx : Fin Δ) (subC : ℕ) : ℕ :=
      (∑ a' ∈ Finset.univ.filter (fun a' : Fin Δ => a'.1 < aIdx.1),
        Option.elim (actInc v a') 0 fun pr =>
          2 ^ (eV v - eMinEdge pr.1) * qOfEdge pr.1) +
      Option.elim (actInc v aIdx) 0 fun pr => subC * qOfEdge pr.1
    let isZeroAct (v : Fin H) (x : Fin μ → Bool) : Bool :=
      !isFrozen v && decide (outWidth v x + inWidth v x = 0)
    let binStep : ℕ := (2 * F / Y) * S_scale * B
    let termPref (idx : Fin numH) (v : Fin H) (x : Fin μ → Bool) : ℕ :=
      let bx := θVal idx (bitsToNat x)
      let p := bx >>> eV v
      let off := bx % 2 ^ eV v
      ∑ x' ∈ Finset.univ.filter (fun x' : Fin (2 ^ μ) =>
          isZeroAct v (natB x'.1) = false ∧
          θVal idx x'.1 >>> eV v = p ∧
          θVal idx x'.1 % 2 ^ eV v < off),
        loadNat v (natB x'.1)
    let termOf (idx : Fin numH) (v : Fin H) (x : Fin μ → Bool) : Fin Y :=
      ⟨min (Y - 1) (termPref idx v x / binStep),
        Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (Nat.two_pow_pos y) Nat.zero_lt_one)⟩
    let edgeWidthAt (e : Fin E) (isDst : Bool) (x : Fin μ → Bool) : ℕ :=
      if isDst then width e (xorV x (shift e)) else width e x
    let unitRank (idx : Fin numH) (e : Fin E) (xSrc : Fin μ → Bool) (chunk : ℕ) : ℕ :=
      let eMin := eMinEdge e
      let bSrc := θVal idx (bitsToNat xSrc)
      let c := bSrc >>> eMin
      let off := bSrc % 2 ^ eMin
      (∑ x' ∈ Finset.univ.filter (fun x' : Fin (2 ^ μ) =>
          θVal idx x'.1 >>> eMin = c ∧
          θVal idx x'.1 % 2 ^ eMin < off),
        (width e (natB x'.1) / u)) + chunk
    let unitOutTerm (idx : Fin numH) (v : Fin H) (x : Fin μ → Bool)
        (aIdx : Fin Δ) (chunk : ℕ) : Fin Y :=
      Option.elim (actInc v aIdx) ⟨0, Nat.two_pow_pos y⟩ fun pr =>
        let e := pr.1; let isDst := pr.2
        let xSrc := if isDst then xorV x (shift e) else x
        let d := eV v - eMinEdge e
        let subC := (θVal idx (bitsToNat x) >>> eMinEdge e) % 2 ^ d
        let rk := unitRank idx e xSrc chunk
        let t := rk / C_out
        ⟨min (Y - 1) (contactOff v aIdx subC + t),
          Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (Nat.two_pow_pos y) Nat.zero_lt_one)⟩
    let unitsAToJ (idx : Fin numH) (v : Fin H) (p : ℕ) (a j : Fin Y) : ℕ :=
      ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
          isZeroAct v (natB x.1) = false ∧
          θVal idx x.1 >>> eV v = p ∧
          termOf idx v (natB x.1) = a),
        ∑ aIdx : Fin Δ,
          Option.elim (actInc v aIdx) 0 fun pr =>
            (Finset.univ.filter fun ch : Fin (edgeWidthAt pr.1 pr.2 (natB x.1) / u) =>
              unitOutTerm idx v (natB x.1) aIdx ch.1 = j).card
    let matM (idx : Fin numH) (v : Fin H) (p : ℕ) (a j : Fin Y) : ℕ :=
      (unitsAToJ idx v p a j + w₀ - 1) / w₀
    let bvnPad (Y L : ℕ) (M : Fin Y → Fin Y → ℕ) : Fin Y → Fin Y → ℕ :=
      Fin.foldl Y (fun R a =>
        Fin.foldl Y (fun R' j =>
          let rSum := ∑ j' : Fin Y, R' a j'
          let cSum := ∑ a' : Fin Y, R' a' j
          let add := min (L - rSum) (L - cSum)
          fun a' j' => if a' = a ∧ j' = j then R' a' j' + add else R' a' j') R) M
    let bvnDecodePerm (Y : ℕ) (hY : 0 < Y) (code : ℕ) (a : Fin Y) : Fin Y :=
      ⟨(code / Y ^ a.1) % Y, Nat.mod_lt _ hY⟩
    let bvnIsValidPerm (Y : ℕ) (hY : 0 < Y) (R : Fin Y → Fin Y → ℕ) (code : ℕ) : Bool :=
      (List.finRange Y).all fun a =>
        decide (0 < R a (bvnDecodePerm Y hY code a)) &&
        (List.finRange Y).all fun a' =>
          decide (a = a' ∨ bvnDecodePerm Y hY code a ≠ bvnDecodePerm Y hY code a')
    let bvnFirstCode (Y : ℕ) (hY : 0 < Y) (R : Fin Y → Fin Y → ℕ) : ℕ :=
      ((List.range (Y ^ Y)).find? (bvnIsValidPerm Y hY R)).getD 0
    let bvnStep (Y : ℕ) (hY : 0 < Y) (R : Fin Y → Fin Y → ℕ) :
        (Fin Y → Fin Y) × (Fin Y → Fin Y → ℕ) :=
      let f := bvnDecodePerm Y hY (bvnFirstCode Y hY R)
      (f, fun a j => if f a = j then R a j - 1 else R a j)
    let bvnDecomp (Y : ℕ) (hY : 0 < Y) (L : ℕ) (M : Fin Y → Fin Y → ℕ) (l : Fin L) :
        Fin Y → Fin Y :=
      (bvnStep Y hY (Nat.iterate (fun R => (bvnStep Y hY R).2) l.1 (bvnPad Y L M))).1
    let bvnPerm (idx : Fin numH) (v : Fin H) (p : ℕ) (l : Fin L_slices) : Fin Y → Fin Y :=
      bvnDecomp Y (Nat.two_pow_pos y) L_slices (matM idx v p) l
    ((∀ v, fExp ≤ eV v ∧ eV v ≤ ϱ) ∧
     (∀ e, eV (src e) ≤ eV (dst e) + stepOf e / 2 ∧
           eV (dst e) ≤ eV (src e) + stepOf e / 2) ∧
     (∑ v : Fin H, (2 ^ μ : ℝ) / (sV v : ℝ)) ≤
       (2 * σ + 4 * M_real) / ((F : ℝ) * (B : ℝ))) ∧
    ((∀ idx v x,
       jV v ≤ jUnm idx v x ∧ jUnm idx v x ≤ ϱ ∧
       baseMarkNat idx v (jUnm idx v x) (θVal idx (bitsToNat x) >>> (ϱ - jUnm idx v x)) = false ∧
       subLoadNat idx v (jUnm idx v x) (θVal idx (bitsToNat x) >>> (ϱ - jUnm idx v x)) ≤
         2 * F * S_scale * B) ∧
     (∀ idx v x, isBadNat idx v (θVal idx (bitsToNat x) >>> eV v) = false →
       jUnm idx v x = jV v) ∧
     (∀ idx e x,
       let j₁ := jUnm idx (src e) x
       let j₂ := jUnm idx (dst e) (xorV x (shift e))
       let p₁ := (θVal idx (bitsToNat x) >>> (ϱ - j₁)) % 2 ^ j₁
       let p₂ := (θVal idx (bitsToNat (xorV x (shift e))) >>> (ϱ - j₂)) % 2 ^ j₂
       let τ_lo := θVal idx (bitsToNat (shift e)) % r
       j₁ ≤ j₂ + stepOf e ∧ j₂ ≤ j₁ + stepOf e ∧
       relCode' ϱ (stepOf e) j₁ j₂ p₂ τ_lo < K_rc' (stepOf e) ∧
       applyRC ϱ (stepOf e) j₁ p₁ τ_lo (relCode' ϱ (stepOf e) j₁ j₂ p₂ τ_lo) = some (j₂, p₂) ∧
       relCode' ϱ (stepOf e) j₂ j₁ p₁ τ_lo < K_rc' (stepOf e) ∧
       applyRC ϱ (stepOf e) j₂ p₂ τ_lo (relCode' ϱ (stepOf e) j₂ j₁ p₁ τ_lo) = some (j₁, p₁))) ∧
    ((∀ e, 1 ≤ qOfEdge e) ∧
     (∀ v, isFrozen v = false →
       (∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) 0 fun pr =>
         2 ^ (eV v - eMinEdge pr.1) * qOfEdge pr.1) < Y / 2) ∧
     (∀ v a₁ a₂ pr₁ pr₂ s₁ s₂,
       isFrozen v = false →
       actInc v a₁ = some pr₁ → actInc v a₂ = some pr₂ →
       s₁ < 2 ^ (eV v - eMinEdge pr₁.1) → s₂ < 2 ^ (eV v - eMinEdge pr₂.1) →
       (a₁ ≠ a₂ ∨ s₁ ≠ s₂) →
       ∀ t₁ t₂, t₁ < qOfEdge pr₁.1 → t₂ < qOfEdge pr₂.1 →
         contactOff v a₁ s₁ + t₁ ≠ contactOff v a₂ s₂ + t₂)) ∧
    (∀ idx v (p : Fin (2 ^ (μ - eV v))) (a : Fin Y),
      isFrozen v = false → isBadNat idx v p.1 = false →
      (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
          isZeroAct v (natB x.1) = false ∧
          θVal idx x.1 >>> eV v = p.1 ∧
          termOf idx v (natB x.1) = a),
        loadNat v (natB x.1)) ≤ (3 * F / Y) * S_scale * B) ∧
    ((∀ idx v x aIdx pr ch,
       isFrozen v = false →
       isBadNat idx v (θVal idx (bitsToNat x) >>> eV v) = false →
       actInc v aIdx = some pr →
       ch < edgeWidthAt pr.1 pr.2 x / u →
       let xSrc := if pr.2 then xorV x (shift pr.1) else x
       let d := eV v - eMinEdge pr.1
       let subC := (θVal idx (bitsToNat x) >>> eMinEdge pr.1) % 2 ^ d
       let rk := unitRank idx pr.1 xSrc ch
       rk / C_out < qOfEdge pr.1 ∧
       (unitOutTerm idx v x aIdx ch).1 = contactOff v aIdx subC + rk / C_out ∧
       contactOff v aIdx subC + rk / C_out < Y / 2) ∧
     (∀ idx v (p : Fin (2 ^ (μ - eV v))) (j : Fin Y),
       isFrozen v = false → isBadNat idx v p.1 = false →
       (∑ a : Fin Y, unitsAToJ idx v p.1 a j) ≤ C_out) ∧
     (∀ idx e (x₁ x₂ : Fin μ → Bool) ch₁ ch₂,
       θVal idx (bitsToNat x₁) >>> eMinEdge e = θVal idx (bitsToNat x₂) >>> eMinEdge e →
       ch₁ < width e x₁ / u → ch₂ < width e x₂ / u →
       unitRank idx e x₁ ch₁ = unitRank idx e x₂ ch₂ →
       x₁ = x₂ ∧ ch₁ = ch₂)) ∧
    (∀ idx v (p : Fin (2 ^ (μ - eV v))),
      isFrozen v = false → isBadNat idx v p.1 = false →
      (∀ a : Fin Y, ∑ j : Fin Y, matM idx v p.1 a j ≤ L_slices) ∧
      (∀ j : Fin Y, ∑ a : Fin Y, matM idx v p.1 a j ≤ L_slices) ∧
      (∀ l : Fin L_slices, Function.Bijective (bvnPerm idx v p.1 l)) ∧
      (∀ a j : Fin Y,
        unitsAToJ idx v p.1 a j ≤
          (Finset.univ.filter fun l : Fin L_slices => bvnPerm idx v p.1 l a = j).card * w₀)) ∧
    ((W_det : ℝ) *
      ((∑ idx : Fin numH, (badLoadNat idx : ℝ) / (S_scale : ℝ)) / (numH : ℝ)) ≤
      M_real + σ) := by
  intro _ _ _ _ _ Y F _ _ _ _ _ _ _ _ _ _ eV _ _ _ _ _ _ _ _ _ _ _ _ _ isBadNat _ _ _ _ _ _ _ termOf _ _ unitOutTerm _ _ _ _ _ _ _ _ _
  have hK1_pos : 1 ≤ K_1 := by rw [hK1_eq]; exact Nat.mul_pos hΔ (Nat.two_pow_pos _)
  have hA := reset_prep_partA
    H E μ ϱ Δ D_full B u S_scale numH s_c K_1 y W_det fExp σ
    hΔ hϱ hϱμ hΔD hu_pos huB hS hnumH_ge hs_c hK1_eq
    hY_ge hf_pos hf_le hrpow_le hσ_cb
    isFrozen src dst shift width loadNat actInc tethInc θVal
    hθ_lt hθ_xor hθ_bij hθ_mix
    hnoFF hactInc_iff hactInc_inj htethInc_iff hload_le hload_ge
  have hB := reset_prep_partB
    H E μ Δ B u S_scale numH K_1 y w₀ fExp
    hu_pos huB hS hK1_pos hw0_pos hY_dvd_2F h2Y2w
    isFrozen src dst shift width loadNat actInc θVal
    hθ_xor hθ_bij eV isBadNat
    hactInc_iff hact_dvd hload_le
    hA.2.2.1.1 hA.2.2.1.2.1 hA.2.2.2.2.1 hA.2.2.2.2.2
  have hC := reset_prep_partC
    H E μ Δ B u S_scale numH y w₀ fExp
    hu_pos huB hS hw0_pos h2Y2w hC_le
    isFrozen src dst shift width loadNat actInc θVal
    eV isBadNat
    hactInc_iff hactInc_inj hload_ge
    termOf unitOutTerm hB.1 hB.2.2.1
  exact ⟨hA.1, hA.2.1, hA.2.2.1, hB.1, hB.2, hC, hA.2.2.2.1⟩

section
attribute [local irreducible] Nat.clog
private lemma mix_extract (μ ϱ : ℕ) (hϱ : 1 ≤ ϱ) (hϱμ : ϱ ≤ μ) :
    let polyMulLoop (a b : ℕ) : ℕ → ℕ → ℕ :=
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc) fun n ih acc =>
        ih (if Nat.testBit a n then acc ^^^ (b <<< n) else acc)
    let polyMulBits (a b : ℕ) : ℕ :=
      polyMulLoop a b (Nat.log 2 a + 1) 0
    let polyRemLoop (b : ℕ) : ℕ → ℕ → ℕ :=
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun a => a) fun step ih a =>
        let db := Nat.log 2 b
        ih (if Nat.testBit a (db + step) then a ^^^ (b <<< step) else a)
    let polyRemBits (a b : ℕ) : ℕ :=
      if b = 0 then a else polyRemLoop b (Nat.log 2 a + 1 - Nat.log 2 b) a
    let polyMulModBits (P a b : ℕ) : ℕ :=
      polyRemBits (polyMulBits a b) P
    let isIrredPolyBits (d P : ℕ) : Bool :=
      decide (2 ^ d ≤ P ∧ P < 2 ^ (d + 1)) &&
        (List.range (2 ^ (d / 2 + 1))).all
          (fun Q => if Q < 2 then true else decide (polyRemBits P Q ≠ 0))
    let irredPoly (d : ℕ) : ℕ :=
      Option.elim ((List.range (2 ^ d)).find? (fun c => isIrredPolyBits d (2 ^ d + c)))
        0 (fun c => 2 ^ d + c)
    let bitParity : ℕ → ℕ → Bool :=
      Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) fun n ih m =>
        xor (ih m) (Nat.testBit m n)
    let polyMulTransBits (d P c z : ℕ) : ℕ :=
      ∑ k ∈ Finset.range d,
        if bitParity d (polyMulModBits P c (1 <<< k) &&& z) then 2 ^ k else 0
    let polyPowModBits (P α : ℕ) : ℕ → ℕ :=
      Nat.rec 1 fun _ ih => polyMulModBits P ih α
    let mixTheta (μ ρ' P L v α x : ℕ) : ℕ :=
      let x0 := x % 2 ^ ρ'
      let y0 := polyMulTransBits ρ' P v x0
      let yHi :=
        (List.range (L - 1)).foldl
          (fun acc m' =>
            let m := m' + 1
            let shift := m * ρ'
            let mask := polyMulTransBits ρ' P (polyPowModBits P α m) x0
            acc ^^^ (mask <<< shift)) ((x >>> ρ') <<< ρ')
      (yHi ^^^ y0) % 2 ^ μ
    let explMixRhoPrime (μ ϱ : ℕ) : ℕ :=
      min μ (Nat.clog 2 (2 * μ * 2 ^ ϱ))
    let explMixL (μ ϱ : ℕ) : ℕ :=
      let ρ' := explMixRhoPrime μ ϱ
      (μ + ρ' - 1) / ρ'
    let explMixNumH (μ ϱ : ℕ) : ℕ :=
      let Q := 2 ^ explMixRhoPrime μ ϱ
      let L := explMixL μ ϱ
      (Q - 1) * (if L = 1 then 1 else Q)
    let mixThetaIdx (μ ϱ idx x : ℕ) : ℕ :=
      let ρ' := explMixRhoPrime μ ϱ
      let L := explMixL μ ϱ
      let Q := 2 ^ ρ'
      let P := irredPoly ρ'
      let A := if L = 1 then 1 else Q
      let v := idx / A + 1
      let α := idx % A
      mixTheta μ ρ' P L v α x
    let numH : ℕ := explMixNumH μ ϱ
    let θVal (idx : Fin numH) (x : ℕ) : ℕ := mixThetaIdx μ ϱ idx.1 x
    1 ≤ numH ∧ numH ≤ 16 * μ ^ 2 * (2 ^ ϱ) ^ 2 ∧
    (∀ (idx : Fin numH) (x : Fin (2 ^ μ)), θVal idx x.1 < 2 ^ μ) ∧
    (∀ (idx : Fin numH) (x y : Fin (2 ^ μ)),
      θVal idx (x.1 ^^^ y.1) = θVal idx x.1 ^^^ θVal idx y.1) ∧
    (∀ idx : Fin numH,
      Function.Bijective fun x : Fin (2 ^ μ) =>
        (⟨θVal idx x.1 % 2 ^ μ, Nat.mod_lt _ (Nat.two_pow_pos μ)⟩ : Fin (2 ^ μ))) ∧
    (∀ (g : Fin (2 ^ μ) → ℝ) (k : ℕ), μ - ϱ ≤ k → k < μ →
      (∑ idx : Fin numH,
        ∑ y : Fin (2 ^ k),
          ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal idx x.1 >>> (μ - k) = y.1), g x) -
            ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), g x) ^ 2) / (numH : ℝ) ≤
        (1 + (2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2 ∧
      (∑ idx : Fin numH,
        ∑ y : Fin (2 ^ k),
          ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal idx x.1 >>> (μ - k) = y.1),
            ∑ x' ∈ (Finset.univ.filter (fun x' : Fin (2 ^ μ) => θVal idx x'.1 >>> (μ - k) = y.1)).erase x,
              g x * g x') / (numH : ℝ) ≤
        ((2 ^ k : ℝ)⁻¹) * (∑ x : Fin (2 ^ μ), g x) ^ 2 +
          ((2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2) := by
  intro polyMulLoop polyMulBits polyRemLoop polyRemBits polyMulModBits
    isIrredPolyBits irredPoly bitParity polyMulTransBits polyPowModBits mixTheta
    explMixRhoPrime explMixL explMixNumH mixThetaIdx numH θVal
  have hmix := SimpleOmega94.halving_mixing.2.2.2 μ ϱ (le_trans hϱ hϱμ) hϱ hϱμ
  set ρ' := explMixRhoPrime μ ϱ
  set L := explMixL μ ϱ
  set Q := 2 ^ ρ'
  set A := if L = 1 then 1 else Q
  have htransfer : ∀ (p₁ p₂ : ℕ), p₁ = p₂ →
      (let f₁ (idx : Fin numH) (x : ℕ) := mixTheta μ ρ' p₁ L (idx.1 / A + 1) (idx.1 % A) x
       let f₂ (idx : Fin numH) (x : ℕ) := mixTheta μ ρ' p₂ L (idx.1 / A + 1) (idx.1 % A) x
       ((∀ (idx : Fin numH) (x : Fin (2 ^ μ)), f₁ idx x.1 < 2 ^ μ) ∧
        (∀ (idx : Fin numH) (x y : Fin (2 ^ μ)), f₁ idx (x.1 ^^^ y.1) = f₁ idx x.1 ^^^ f₁ idx y.1) ∧
        (∀ idx : Fin numH, Function.Bijective fun x : Fin (2 ^ μ) =>
          (⟨f₁ idx x.1 % 2 ^ μ, Nat.mod_lt _ (Nat.two_pow_pos μ)⟩ : Fin (2 ^ μ))) ∧
        (∀ (g : Fin (2 ^ μ) → ℝ) (k : ℕ), μ - ϱ ≤ k → k < μ →
          (∑ idx : Fin numH, ∑ y : Fin (2 ^ k),
            ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => f₁ idx x.1 >>> (μ - k) = y.1), g x) -
              ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), g x) ^ 2) / (numH : ℝ) ≤
            (1 + (2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2 ∧
          (∑ idx : Fin numH, ∑ y : Fin (2 ^ k),
            ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => f₁ idx x.1 >>> (μ - k) = y.1),
              ∑ x' ∈ (Finset.univ.filter (fun x' : Fin (2 ^ μ) => f₁ idx x'.1 >>> (μ - k) = y.1)).erase x,
                g x * g x') / (numH : ℝ) ≤
            ((2 ^ k : ℝ)⁻¹) * (∑ x : Fin (2 ^ μ), g x) ^ 2 +
              ((2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2)) →
       ((∀ (idx : Fin numH) (x : Fin (2 ^ μ)), f₂ idx x.1 < 2 ^ μ) ∧
        (∀ (idx : Fin numH) (x y : Fin (2 ^ μ)), f₂ idx (x.1 ^^^ y.1) = f₂ idx x.1 ^^^ f₂ idx y.1) ∧
        (∀ idx : Fin numH, Function.Bijective fun x : Fin (2 ^ μ) =>
          (⟨f₂ idx x.1 % 2 ^ μ, Nat.mod_lt _ (Nat.two_pow_pos μ)⟩ : Fin (2 ^ μ))) ∧
        (∀ (g : Fin (2 ^ μ) → ℝ) (k : ℕ), μ - ϱ ≤ k → k < μ →
          (∑ idx : Fin numH, ∑ y : Fin (2 ^ k),
            ((∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => f₂ idx x.1 >>> (μ - k) = y.1), g x) -
              ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), g x) ^ 2) / (numH : ℝ) ≤
            (1 + (2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2 ∧
          (∑ idx : Fin numH, ∑ y : Fin (2 ^ k),
            ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => f₂ idx x.1 >>> (μ - k) = y.1),
              ∑ x' ∈ (Finset.univ.filter (fun x' : Fin (2 ^ μ) => f₂ idx x'.1 >>> (μ - k) = y.1)).erase x,
                g x * g x') / (numH : ℝ) ≤
            ((2 ^ k : ℝ)⁻¹) * (∑ x : Fin (2 ^ μ), g x) ^ 2 +
              ((2 ^ (μ - k) : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2))) :=
    fun p₁ p₂ hp h => by subst hp; exact h
  refine ⟨hmix.1, hmix.2.1, htransfer _ (irredPoly ρ') ?_ hmix.2.2⟩
  dsimp only [irredPoly]
  generalize (List.range (2 ^ ρ')).find? (fun c => isIrredPolyBits ρ' (2 ^ ρ' + c)) = opt
  cases opt <;> rfl
end

end SimpleOmega94.HalvingResetPrep

section
attribute [local irreducible] Nat.clog List.find? List.range
open SimpleOmega94 in
theorem solution :
    let xorVec {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool := fun i => xor (x i) (y i)
    let natToBits {n : ℕ} (m : ℕ) : Fin n → Bool := fun i => Nat.testBit m i.1
    let polyMulLoop (a b : ℕ) : ℕ → ℕ → ℕ :=
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc) fun n ih acc =>
        ih (if Nat.testBit a n then acc ^^^ (b <<< n) else acc)
    let polyMulBits (a b : ℕ) : ℕ :=
      polyMulLoop a b (Nat.log 2 a + 1) 0
    let polyRemLoop (b : ℕ) : ℕ → ℕ → ℕ :=
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun a => a) fun step ih a =>
        let db := Nat.log 2 b
        ih (if Nat.testBit a (db + step) then a ^^^ (b <<< step) else a)
    let polyRemBits (a b : ℕ) : ℕ :=
      if b = 0 then a else polyRemLoop b (Nat.log 2 a + 1 - Nat.log 2 b) a
    let polyMulModBits (P a b : ℕ) : ℕ :=
      polyRemBits (polyMulBits a b) P
    let isIrredPolyBits (d P : ℕ) : Bool :=
      decide (2 ^ d ≤ P ∧ P < 2 ^ (d + 1)) &&
        (List.range (2 ^ (d / 2 + 1))).all
          (fun Q => if Q < 2 then true else decide (polyRemBits P Q ≠ 0))
    let irredPoly (d : ℕ) : ℕ :=
      Option.elim ((List.range (2 ^ d)).find? (fun c => isIrredPolyBits d (2 ^ d + c)))
        0 (fun c => 2 ^ d + c)
    let bitParity : ℕ → ℕ → Bool :=
      Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) fun n ih m =>
        xor (ih m) (Nat.testBit m n)
    let polyMulTransBits (d P c z : ℕ) : ℕ :=
      ∑ k ∈ Finset.range d,
        if bitParity d (polyMulModBits P c (1 <<< k) &&& z) then 2 ^ k else 0
    let polyPowModBits (P α : ℕ) : ℕ → ℕ :=
      Nat.rec 1 fun _ ih => polyMulModBits P ih α
    let mixTheta (μ ρ' P L v α x : ℕ) : ℕ :=
      let x0 := x % 2 ^ ρ'
      let y0 := polyMulTransBits ρ' P v x0
      let yHi :=
        (List.range (L - 1)).foldl
          (fun acc m' =>
            let m := m' + 1
            let shift := m * ρ'
            let mask := polyMulTransBits ρ' P (polyPowModBits P α m) x0
            acc ^^^ (mask <<< shift)) ((x >>> ρ') <<< ρ')
      (yHi ^^^ y0) % 2 ^ μ
    let explMixRhoPrime (μ ϱ : ℕ) : ℕ :=
      min μ (Nat.clog 2 (2 * μ * 2 ^ ϱ))
    let explMixL (μ ϱ : ℕ) : ℕ :=
      let ρ' := explMixRhoPrime μ ϱ
      (μ + ρ' - 1) / ρ'
    let explMixNumH (μ ϱ : ℕ) : ℕ :=
      let Q := 2 ^ explMixRhoPrime μ ϱ
      let L := explMixL μ ϱ
      (Q - 1) * (if L = 1 then 1 else Q)
    let mixThetaIdx (μ ϱ idx x : ℕ) : ℕ :=
      let ρ' := explMixRhoPrime μ ϱ
      let L := explMixL μ ϱ
      let Q := 2 ^ ρ'
      let P := irredPoly ρ'
      let A := if L = 1 then 1 else Q
      let v := idx / A + 1
      let α := idx % A
      mixTheta μ ρ' P L v α x
    let K_rc (sMax : ℕ) : ℕ := sMax + 1 + 2 ^ (sMax + 1)
    let _colSlot (j p : ℕ) : ℕ := 2 ^ j - 1 + p
    let _depthOfSlot (sl : ℕ) : ℕ := Nat.log 2 (sl + 1)
    let _prefixOfSlot (sl : ℕ) : ℕ := sl + 1 - 2 ^ Nat.log 2 (sl + 1)
    let applyRelCode (ϱ sMax j₁ p₁ τ_lo rc : ℕ) : Option (ℕ × ℕ) :=
      if rc ≤ sMax then
        if rc ≤ j₁ then
          some (j₁ - rc, (p₁ ^^^ (τ_lo >>> (ϱ - j₁))) >>> rc)
        else none
      else
        let m := rc - (sMax + 1) + 2
        let d := Nat.log 2 m
        let q := m - 2 ^ d
        if 1 ≤ d ∧ d ≤ sMax ∧ j₁ + d ≤ ϱ then
          let j₂ := j₁ + d
          some (j₂, ((p₁ <<< d) ^^^ q) ^^^ (τ_lo >>> (ϱ - j₂)))
        else none
    let relCodeOf (ϱ sMax j₁ j₂ p₂ τ_lo : ℕ) : ℕ :=
      if j₂ ≤ j₁ then j₁ - j₂
      else
        let d := j₂ - j₁
        let q := (p₂ ^^^ (τ_lo >>> (ϱ - j₂))) % 2 ^ d
        (sMax + 1) + (2 ^ d + q - 2)
    let bvnPad (Y L : ℕ) (M : Fin Y → Fin Y → ℕ) : Fin Y → Fin Y → ℕ :=
      Fin.foldl Y (fun R a =>
        Fin.foldl Y (fun R' j =>
          let rSum := ∑ j' : Fin Y, R' a j'
          let cSum := ∑ a' : Fin Y, R' a' j
          let add := min (L - rSum) (L - cSum)
          fun a' j' => if a' = a ∧ j' = j then R' a' j' + add else R' a' j') R) M
    let bvnDecodePerm (Y : ℕ) (hY : 0 < Y) (code : ℕ) (a : Fin Y) : Fin Y :=
      ⟨(code / Y ^ a.1) % Y, Nat.mod_lt _ hY⟩
    let bvnIsValidPerm (Y : ℕ) (hY : 0 < Y) (R : Fin Y → Fin Y → ℕ) (code : ℕ) : Bool :=
      (List.finRange Y).all fun a =>
        decide (0 < R a (bvnDecodePerm Y hY code a)) &&
        (List.finRange Y).all fun a' =>
          decide (a = a' ∨ bvnDecodePerm Y hY code a ≠ bvnDecodePerm Y hY code a')
    let bvnFirstCode (Y : ℕ) (hY : 0 < Y) (R : Fin Y → Fin Y → ℕ) : ℕ :=
      ((List.range (Y ^ Y)).find? (bvnIsValidPerm Y hY R)).getD 0
    let bvnStep (Y : ℕ) (hY : 0 < Y) (R : Fin Y → Fin Y → ℕ) :
        (Fin Y → Fin Y) × (Fin Y → Fin Y → ℕ) :=
      let f := bvnDecodePerm Y hY (bvnFirstCode Y hY R)
      (f, fun a j => if f a = j then R a j - 1 else R a j)
    let bvnDecomp (Y : ℕ) (hY : 0 < Y) (L : ℕ) (M : Fin Y → Fin Y → ℕ) (l : Fin L) :
        Fin Y → Fin Y :=
      (bvnStep Y hY (Nat.iterate (fun R => (bvnStep Y hY R).2) l.1 (bvnPad Y L M))).1
    ∀ (a Δ : ℕ), 2 ≤ a → 1 ≤ Δ →
      let s_c : ℕ := 64 * Nat.clog 2 (2 * Δ)
      let K_1 : ℕ := Δ * 2 ^ (s_c / 2)
      let y : ℕ := Nat.clog 2 (16 * K_1 + 2)
      let Y : ℕ := 2 ^ y
      let w₀ : ℕ := y ^ a
      let _h_row : ℕ := max 1 (Nat.clog 2 w₀)
      let h_rc : ℕ := max 1 (Nat.clog 2 (K_rc s_c))
      let h_bad : ℕ := max 1 (Nat.clog 2 (Δ * K_rc s_c))
      let W_det : ℕ := 2 * h_bad + y + h_rc + 4
      let m_f : ℕ := Nat.clog 2 (2 * Y ^ 2 * w₀ + 18 * W_det * K_1 ^ 2 + 1104 * W_det + 1)
      let fExp : ℕ := 8 * m_f
      let F : ℕ := 2 ^ fExp
      let c_res : ℕ := F
      ∀ (H E μ ϱ D_full B u S_scale : ℕ) (σ : ℝ),
        1 ≤ ϱ → ∀ (_hϱμ : ϱ ≤ μ), Δ ≤ D_full → 1 ≤ u → u ≤ B →
        1 ≤ S_scale → c_res ≤ 2 ^ ϱ →
        ((c_res * H * 2 ^ μ * B : ℕ) : ℝ) / ((2 ^ ϱ : ℕ) : ℝ) ≤ σ →
        ∀ (isFrozen : Fin H → Bool)
          (src dst : Fin E → Fin H)
          (shift : Fin E → (Fin μ → Bool))
          (width : Fin E → (Fin μ → Bool) → ℕ)
          (loadNat : Fin H → (Fin μ → Bool) → ℕ)
          (actInc : Fin H → Fin Δ → Option (Fin E × Bool))
          (tethInc : Fin H → Fin D_full → Option (Fin E × Bool)),
          let r : ℕ := 2 ^ ϱ
          let _μ_out : ℕ := μ - ϱ
          let numH : ℕ := explMixNumH μ ϱ
          let s_teth : ℕ := 64 * Nat.clog 2 (4 * D_full)
          let isActEdge : Fin E → Bool := fun e => !isFrozen (src e) && !isFrozen (dst e)
          let isTether : Fin E → Bool := fun e => isFrozen (src e) != isFrozen (dst e)
          let stepOf : Fin E → ℕ := fun e => if isTether e then s_teth else s_c
          let outWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
            ∑ e ∈ Finset.univ.filter (fun e => src e = v), width e x
          let inWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
            ∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e (xorVec x (shift e))
          let M_real : ℝ :=
            (∑ v : Fin H, ∑ x : Fin μ → Bool, (loadNat v x : ℝ)) / (S_scale : ℝ)
          let θVal (idx : Fin numH) (x : ℕ) : ℕ := mixThetaIdx μ ϱ idx.1 x
          let baseExpInitNat (v : Fin H) : ℕ :=
            let sumL := ∑ x : Fin (2 ^ μ), loadNat v (natToBits x.1)
            ((List.range (ϱ + 1)).reverse.find? fun e =>
              decide (fExp ≤ e ∧ 2 ^ e * sumL ≤ F * S_scale * B * 2 ^ μ)).getD fExp
          let baseExpStepNat (eCur : Fin H → ℕ) (v : Fin H) : ℕ :=
            let s1 := (Finset.univ.filter fun e : Fin E => src e = v).fold min (eCur v)
              (fun e => eCur (dst e) + stepOf e / 2)
            (Finset.univ.filter fun e : Fin E => dst e = v).fold min s1
              (fun e => eCur (src e) + stepOf e / 2)
          let eV : Fin H → ℕ := Nat.iterate baseExpStepNat (ϱ + 1) baseExpInitNat
          let sV (v : Fin H) : ℕ := 2 ^ eV v
          let jV (v : Fin H) : ℕ := ϱ - eV v
          let subLoadNat (idx : Fin numH) (v : Fin H) (j p : ℕ) : ℕ :=
            ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal idx x.1 >>> (ϱ - j) = p),
              loadNat v (natToBits x.1)
          let baseMarkTableNat (idx : Fin numH) : ℕ → ℕ → Fin H → ℕ → Bool :=
            Nat.rec
              (fun _ v p => decide (subLoadNat idx v ϱ p > 2 * F * S_scale * B))
              (fun rem prev r' v p =>
                if r' ≤ rem then prev r' v p
                else
                  let j := ϱ - (rem + 1)
                  decide (subLoadNat idx v j p > 2 * F * S_scale * B) ||
                  prev rem v (2 * p) || prev rem v (2 * p + 1) ||
                  (List.finRange E).any fun e =>
                    let s := stepOf e
                    if 1 ≤ s ∧ s ≤ rem + 1 then
                      let τs := θVal idx (bitsToNat (shift e)) >>> (ϱ - (j + s))
                      (List.range (2 ^ s)).any fun q =>
                        let p' := ((p <<< s) ^^^ q) ^^^ τs
                        (decide (src e = v) && prev (rem + 1 - s) (dst e) p') ||
                        (decide (dst e = v) && prev (rem + 1 - s) (src e) p')
                    else false)
          let baseMarkNat (idx : Fin numH) (v : Fin H) (j p : ℕ) : Bool :=
            baseMarkTableNat idx ϱ (ϱ - j) v p
          let jUnm (idx : Fin numH) (v : Fin H) (x : Fin μ → Bool) : ℕ :=
            ((List.range (ϱ + 1)).find? fun j =>
              decide (jV v ≤ j) && !baseMarkNat idx v j (θVal idx (bitsToNat x) >>> (ϱ - j))).getD ϱ
          let eMinEdge (e : Fin E) : ℕ := min (eV (src e)) (eV (dst e))
          let sumWEdge (e : Fin E) : ℕ :=
            ∑ x : Fin (2 ^ μ), if isActEdge e then width e (natToBits x.1) else 0
          let numCap (e : Fin E) : ℕ :=
            sumWEdge e * K_1 + 2 ^ (μ - eMinEdge e) * F * B
          let denCap (e : Fin E) : ℕ :=
            2 ^ (μ - eMinEdge e) * K_1
          let qOfEdge (e : Fin E) : ℕ :=
            (numCap e * Y + denCap e * (8 * F * B) - 1) / (denCap e * (8 * F * B))
          let contactLoadNat (idx : Fin numH) (e : Fin E) (c : ℕ) : ℕ :=
            ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal idx x.1 >>> eMinEdge e = c),
              if isActEdge e then width e (natToBits x.1) else 0
          let contactOverNat (idx : Fin numH) (e : Fin E) (c : ℕ) : Bool :=
            decide (contactLoadNat idx e c * denCap e > numCap e)
          let isBadNat (idx : Fin numH) (v : Fin H) (p : ℕ) : Bool :=
            baseMarkNat idx v (jV v) p ||
            (!isFrozen v &&
              (List.finRange Δ).any fun aIdx =>
                Option.elim (actInc v aIdx) false fun pr =>
                  let e := pr.1; let isDst := pr.2
                  let d := eV v - eMinEdge e
                  let τc := θVal idx (bitsToNat (shift e)) >>> eMinEdge e
                  (List.range (2 ^ d)).any fun subC =>
                    let c := if isDst then ((p <<< d) ^^^ subC) ^^^ τc else (p <<< d) ^^^ subC
                    contactOverNat idx e c)
          let badLoadNat (idx : Fin numH) : ℕ :=
            ∑ v : Fin H, ∑ p : Fin (2 ^ (μ - eV v)),
              if isBadNat idx v p.1 then subLoadNat idx v (jV v) p.1 else 0
          let C_out : ℕ := (8 * F * B) / (Y * u) + 1
          let L_slices : ℕ := (10 * F * B) / (Y * u * w₀) + 1
          let contactOff (v : Fin H) (aIdx : Fin Δ) (subC : ℕ) : ℕ :=
            (∑ a' ∈ Finset.univ.filter (fun a' : Fin Δ => a'.1 < aIdx.1),
              Option.elim (actInc v a') 0 fun pr =>
                2 ^ (eV v - eMinEdge pr.1) * qOfEdge pr.1) +
            Option.elim (actInc v aIdx) 0 fun pr => subC * qOfEdge pr.1
          let isZeroAct (v : Fin H) (x : Fin μ → Bool) : Bool :=
            !isFrozen v && decide (outWidth v x + inWidth v x = 0)
          let binStep : ℕ := (2 * F / Y) * S_scale * B
          let termPref (idx : Fin numH) (v : Fin H) (x : Fin μ → Bool) : ℕ :=
            let bx := θVal idx (bitsToNat x)
            let p := bx >>> eV v
            let off := bx % 2 ^ eV v
            ∑ x' ∈ Finset.univ.filter (fun x' : Fin (2 ^ μ) =>
                isZeroAct v (natToBits x'.1) = false ∧
                θVal idx x'.1 >>> eV v = p ∧
                θVal idx x'.1 % 2 ^ eV v < off),
              loadNat v (natToBits x'.1)
          let termOf (idx : Fin numH) (v : Fin H) (x : Fin μ → Bool) : Fin Y :=
            ⟨min (Y - 1) (termPref idx v x / binStep),
              Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (Nat.two_pow_pos y) Nat.zero_lt_one)⟩
          let edgeWidthAt (e : Fin E) (isDst : Bool) (x : Fin μ → Bool) : ℕ :=
            if isDst then width e (xorVec x (shift e)) else width e x
          let unitRank (idx : Fin numH) (e : Fin E) (xSrc : Fin μ → Bool) (chunk : ℕ) : ℕ :=
            let eMin := eMinEdge e
            let bSrc := θVal idx (bitsToNat xSrc)
            let c := bSrc >>> eMin
            let off := bSrc % 2 ^ eMin
            (∑ x' ∈ Finset.univ.filter (fun x' : Fin (2 ^ μ) =>
                θVal idx x'.1 >>> eMin = c ∧
                θVal idx x'.1 % 2 ^ eMin < off),
              (width e (natToBits x'.1) / u)) + chunk
          let unitOutTerm (idx : Fin numH) (v : Fin H) (x : Fin μ → Bool)
              (aIdx : Fin Δ) (chunk : ℕ) : Fin Y :=
            Option.elim (actInc v aIdx) ⟨0, Nat.two_pow_pos y⟩ fun pr =>
              let e := pr.1; let isDst := pr.2
              let xSrc := if isDst then xorVec x (shift e) else x
              let d := eV v - eMinEdge e
              let subC := (θVal idx (bitsToNat x) >>> eMinEdge e) % 2 ^ d
              let rk := unitRank idx e xSrc chunk
              let t := rk / C_out
              ⟨min (Y - 1) (contactOff v aIdx subC + t),
                Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (Nat.two_pow_pos y) Nat.zero_lt_one)⟩
          let unitsAToJ (idx : Fin numH) (v : Fin H) (p : ℕ) (a j : Fin Y) : ℕ :=
            ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
                isZeroAct v (natToBits x.1) = false ∧
                θVal idx x.1 >>> eV v = p ∧
                termOf idx v (natToBits x.1) = a),
              ∑ aIdx : Fin Δ,
                Option.elim (actInc v aIdx) 0 fun pr =>
                  (Finset.univ.filter fun ch : Fin (edgeWidthAt pr.1 pr.2 (natToBits x.1) / u) =>
                    unitOutTerm idx v (natToBits x.1) aIdx ch.1 = j).card
          let matM (idx : Fin numH) (v : Fin H) (p : ℕ) (a j : Fin Y) : ℕ :=
            (unitsAToJ idx v p a j + w₀ - 1) / w₀
          let bvnPerm (idx : Fin numH) (v : Fin H) (p : ℕ) (l : Fin L_slices) : Fin Y → Fin Y :=
            bvnDecomp Y (Nat.two_pow_pos y) L_slices (matM idx v p) l
          (∀ e : Fin E, ¬(isFrozen (src e) = true ∧ isFrozen (dst e) = true)) →
          (∀ v : Fin H, isFrozen v = false →
            ∀ (e : Fin E) (isDst : Bool),
              (isActEdge e = true ∧ (if isDst then dst e = v else src e = v)) ↔
                ∃ idx : Fin Δ, actInc v idx = some (e, isDst)) →
          (∀ v idx₁ idx₂ p, actInc v idx₁ = some p → actInc v idx₂ = some p → idx₁ = idx₂) →
          (∀ v : Fin H,
            ∀ (e : Fin E) (isDst : Bool),
              (isTether e = true ∧ (if isDst then dst e = v else src e = v)) ↔
                ∃ idx : Fin D_full, tethInc v idx = some (e, isDst)) →
          (∀ v idx₁ idx₂ p, tethInc v idx₁ = some p → tethInc v idx₂ = some p → idx₁ = idx₂) →
          (∀ e x, isActEdge e = true → u ∣ width e x) →
          (∀ v x, loadNat v x ≤ S_scale * B) →
          (∀ v x, isFrozen v = false →
            S_scale * (outWidth v x + inWidth v x) ≤ loadNat v x) →
          (1 ≤ numH ∧ numH ≤ 16 * μ ^ 2 * r ^ 2 ∧
           1 ≤ y ∧ 16 * K_1 + 2 ≤ Y ∧ 1 ≤ w₀ ∧ Y ∣ 2 * F ∧ 2 * Y ^ 2 * w₀ ≤ F ∧
           1 ≤ fExp ∧ fExp ≤ ϱ ∧
           L_slices * Y * w₀ * u ≤ 11 * F * B ∧
           C_out * u * Y ≤ 9 * F * B ∧
           Nat.log 2 (2 * (D_full * K_rc s_teth * (Y + 1) + 3)) ≤ 270 * Nat.log 2 (2 * D_full) ∧
           (∀ (idx : Fin numH) (x : Fin (2 ^ μ)), θVal idx x.1 < 2 ^ μ) ∧
           (∀ (idx : Fin numH) (x y : Fin (2 ^ μ)),
             θVal idx (x.1 ^^^ y.1) = θVal idx x.1 ^^^ θVal idx y.1) ∧
           (∀ idx : Fin numH,
             Function.Bijective fun x : Fin (2 ^ μ) =>
               (⟨θVal idx x.1 % 2 ^ μ, Nat.mod_lt _ (Nat.two_pow_pos μ)⟩ : Fin (2 ^ μ)))) ∧
          ((∀ v, fExp ≤ eV v ∧ eV v ≤ ϱ) ∧
           (∀ e, eV (src e) ≤ eV (dst e) + stepOf e / 2 ∧
                 eV (dst e) ≤ eV (src e) + stepOf e / 2) ∧
           (∑ v : Fin H, (2 ^ μ : ℝ) / (sV v : ℝ)) ≤
             (2 * σ + 4 * M_real) / ((F : ℝ) * (B : ℝ))) ∧
          ((∀ idx v x,
             jV v ≤ jUnm idx v x ∧ jUnm idx v x ≤ ϱ ∧
             baseMarkNat idx v (jUnm idx v x) (θVal idx (bitsToNat x) >>> (ϱ - jUnm idx v x)) = false ∧
             subLoadNat idx v (jUnm idx v x) (θVal idx (bitsToNat x) >>> (ϱ - jUnm idx v x)) ≤
               2 * F * S_scale * B) ∧
           (∀ idx v x, isBadNat idx v (θVal idx (bitsToNat x) >>> eV v) = false →
             jUnm idx v x = jV v) ∧
           (∀ idx e x,
             let j₁ := jUnm idx (src e) x
             let j₂ := jUnm idx (dst e) (xorVec x (shift e))
             let p₁ := (θVal idx (bitsToNat x) >>> (ϱ - j₁)) % 2 ^ j₁
             let p₂ := (θVal idx (bitsToNat (xorVec x (shift e))) >>> (ϱ - j₂)) % 2 ^ j₂
             let τ_lo := θVal idx (bitsToNat (shift e)) % r
             j₁ ≤ j₂ + stepOf e ∧ j₂ ≤ j₁ + stepOf e ∧
             relCodeOf ϱ (stepOf e) j₁ j₂ p₂ τ_lo < K_rc (stepOf e) ∧
             applyRelCode ϱ (stepOf e) j₁ p₁ τ_lo (relCodeOf ϱ (stepOf e) j₁ j₂ p₂ τ_lo) = some (j₂, p₂) ∧
             relCodeOf ϱ (stepOf e) j₂ j₁ p₁ τ_lo < K_rc (stepOf e) ∧
             applyRelCode ϱ (stepOf e) j₂ p₂ τ_lo (relCodeOf ϱ (stepOf e) j₂ j₁ p₁ τ_lo) = some (j₁, p₁))) ∧
          ((∀ e, 1 ≤ qOfEdge e) ∧
           (∀ v, isFrozen v = false →
             (∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) 0 fun pr =>
               2 ^ (eV v - eMinEdge pr.1) * qOfEdge pr.1) < Y / 2) ∧
           (∀ v a₁ a₂ pr₁ pr₂ s₁ s₂,
             isFrozen v = false →
             actInc v a₁ = some pr₁ → actInc v a₂ = some pr₂ →
             s₁ < 2 ^ (eV v - eMinEdge pr₁.1) → s₂ < 2 ^ (eV v - eMinEdge pr₂.1) →
             (a₁ ≠ a₂ ∨ s₁ ≠ s₂) →
             ∀ t₁ t₂, t₁ < qOfEdge pr₁.1 → t₂ < qOfEdge pr₂.1 →
               contactOff v a₁ s₁ + t₁ ≠ contactOff v a₂ s₂ + t₂)) ∧
          (∀ idx v (p : Fin (2 ^ (μ - eV v))) (a : Fin Y),
            isFrozen v = false → isBadNat idx v p.1 = false →
            (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
                isZeroAct v (natToBits x.1) = false ∧
                θVal idx x.1 >>> eV v = p.1 ∧
                termOf idx v (natToBits x.1) = a),
              loadNat v (natToBits x.1)) ≤ (3 * F / Y) * S_scale * B) ∧
          ((∀ idx v x aIdx pr ch,
             isFrozen v = false →
             isBadNat idx v (θVal idx (bitsToNat x) >>> eV v) = false →
             actInc v aIdx = some pr →
             ch < edgeWidthAt pr.1 pr.2 x / u →
             let xSrc := if pr.2 then xorVec x (shift pr.1) else x
             let d := eV v - eMinEdge pr.1
             let subC := (θVal idx (bitsToNat x) >>> eMinEdge pr.1) % 2 ^ d
             let rk := unitRank idx pr.1 xSrc ch
             rk / C_out < qOfEdge pr.1 ∧
             (unitOutTerm idx v x aIdx ch).1 = contactOff v aIdx subC + rk / C_out ∧
             contactOff v aIdx subC + rk / C_out < Y / 2) ∧
           (∀ idx v (p : Fin (2 ^ (μ - eV v))) (j : Fin Y),
             isFrozen v = false → isBadNat idx v p.1 = false →
             (∑ a : Fin Y, unitsAToJ idx v p.1 a j) ≤ C_out) ∧
           (∀ idx e (x₁ x₂ : Fin μ → Bool) ch₁ ch₂,
             θVal idx (bitsToNat x₁) >>> eMinEdge e = θVal idx (bitsToNat x₂) >>> eMinEdge e →
             ch₁ < width e x₁ / u → ch₂ < width e x₂ / u →
             unitRank idx e x₁ ch₁ = unitRank idx e x₂ ch₂ →
             x₁ = x₂ ∧ ch₁ = ch₂)) ∧
          (∀ idx v (p : Fin (2 ^ (μ - eV v))),
            isFrozen v = false → isBadNat idx v p.1 = false →
            (∀ a : Fin Y, ∑ j : Fin Y, matM idx v p.1 a j ≤ L_slices) ∧
            (∀ j : Fin Y, ∑ a : Fin Y, matM idx v p.1 a j ≤ L_slices) ∧
            (∀ l : Fin L_slices, Function.Bijective (bvnPerm idx v p.1 l)) ∧
            (∀ a j : Fin Y,
              unitsAToJ idx v p.1 a j ≤
                (Finset.univ.filter fun l : Fin L_slices => bvnPerm idx v p.1 l a = j).card * w₀)) ∧
          ((W_det : ℝ) *
            ((∑ idx : Fin numH, (badLoadNat idx : ℝ) / (S_scale : ℝ)) / (numH : ℝ)) ≤
            M_real + σ) := by
  intro xorVec natToBits polyMulLoop polyMulBits polyRemLoop polyRemBits polyMulModBits
    isIrredPolyBits irredPoly bitParity polyMulTransBits polyPowModBits mixTheta
    explMixRhoPrime explMixL explMixNumH mixThetaIdx K_rc colSlot depthOfSlot prefixOfSlot
    applyRelCode relCodeOf bvnPad bvnDecodePerm bvnIsValidPerm bvnFirstCode bvnStep bvnDecomp
    a Δ ha hΔ s_c K_1 y Y w₀ h_row h_rc h_bad W_det m_f fExp F c_res
    H E μ ϱ D_full B u S_scale σ hϱ hϱμ hΔD hu_pos huB hS hr_ge hσ
    isFrozen src dst shift width loadNat actInc tethInc
    r μ_out numH s_teth isActEdge isTether stepOf outWidth inWidth M_real θVal
    baseExpInitNat baseExpStepNat eV sV jV subLoadNat baseMarkTableNat baseMarkNat jUnm
    eMinEdge sumWEdge numCap denCap qOfEdge contactLoadNat contactOverNat isBadNat badLoadNat
    C_out L_slices contactOff isZeroAct binStep termPref termOf edgeWidthAt unitRank unitOutTerm
    unitsAToJ matM bvnPerm
    hnoFF hactInc_iff hactInc_inj htethInc_iff htethInc_inj hact_dvd hload_le hload_ge
  -- 1. Parameter bounds & mixing properties
  have hPB := HalvingResetPrep.reset_param_bounds (ϱ := ϱ) ha hΔ hu_pos huB hr_ge
  rcases hPB with ⟨hy_pos, hY_ge, hw0_pos, hY_dvd_2F, h2Y2w, hf_pos, hf_le, hL_le, hC_le, hrpow_le⟩
  have hDlog := HalvingResetPrep.D_full_out_log_bound hΔ hΔD
  have hmix := HalvingResetPrep.mix_extract μ ϱ hϱ hϱμ
  have hσ_cb : (((2 ^ fExp * H * 2 ^ μ : ℕ) : ℝ) * (B : ℝ)) / ((2 ^ ϱ : ℕ) : ℝ) ≤ σ := by
    have hnum : ((c_res * H * 2 ^ μ * B : ℕ) : ℝ) = ((2 ^ fExp * H * 2 ^ μ : ℕ) : ℝ) * (B : ℝ) := by
      dsimp only [c_res, F]; rw [Nat.cast_mul]
    rw [← hnum]; exact hσ
  have hcomb := HalvingResetPrep.reset_prep_combine
    H E μ ϱ Δ D_full B u S_scale numH s_c K_1 y w₀ W_det fExp σ
    hΔ hϱ hϱμ hΔD hu_pos huB hS hmix.1 rfl rfl
    hY_ge hw0_pos hY_dvd_2F h2Y2w hf_pos hf_le hC_le hrpow_le hσ_cb
    isFrozen src dst shift width loadNat actInc tethInc θVal
    hmix.2.2.1 hmix.2.2.2.1 hmix.2.2.2.2.1 hmix.2.2.2.2.2
    hnoFF hactInc_iff hactInc_inj htethInc_iff hact_dvd hload_le hload_ge
  exact ⟨⟨hmix.1, hmix.2.1, hy_pos, hY_ge, hw0_pos, hY_dvd_2F, h2Y2w, hf_pos, hf_le,
          hL_le, hC_le, hDlog, hmix.2.2.1, hmix.2.2.2.1, hmix.2.2.2.2.1⟩, hcomb⟩

end
