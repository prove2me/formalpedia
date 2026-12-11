-- Prove2me | solution 1 for CarryRNG.AWC.out_eq_reversed_digits
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T16:01:27.889927+00:00
-- url     : https://prove2.me/submissions/f62cee32-4608-4209-9d7f-52b97b314e3d

import Mathlib
import Definitions.hex_5f.hex_96.Def_CarryRNG_AWC_out
import Definitions.hex_8e.hex_c0.Def_CarryRNG_AWC_zeroSeed
import Definitions.hex_02.hex_f7.Def_CarryRNG_AWC_topSeed
import Definitions.hex_ac.hex_7c.Def_CarryRNG_AWC_modulus
import Definitions.hex_17.hex_e3.Def_CarryRNG_AWC_digit

open CarryRNG.AWC

namespace CarryRNGSol

variable (b : ℕ) (L : Lags)

/-- digit values extended by zero. -/
def xv (z : State b L.r) (i : ℕ) : ℕ := if h : i < L.r then (z.x ⟨i, h⟩).val else 0

def Aval (z : State b L.r) : ℕ := ∑ i ∈ Finset.range L.r, xv b L z i * b ^ i

def Bval (z : State b L.r) : ℕ := ∑ i ∈ Finset.range L.s, xv b L z (L.r - L.s + i) * b ^ i

def Kval (z : State b L.r) : ℕ := Aval b L z + Bval b L z + z.c.val

lemma xv_step_lt (z : State b L.r) (i : ℕ) (hi : i + 1 < L.r) :
    xv b L (step b L z) i = xv b L z (i + 1) := by
  unfold xv
  rw [dif_pos (by omega), dif_pos hi]
  simp [step, hi]

lemma xv_step_last (z : State b L.r) :
    xv b L (step b L z) (L.r - 1) + b * (step b L z).c.val =
      xv b L z 0 + xv b L z (L.r - L.s) + z.c.val := by
  have hs := L.hs
  have hsr := L.hsr
  unfold xv
  rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
  have h0 := (z.x ⟨0, by omega⟩).isLt
  have h1 := (z.x ⟨L.r - L.s, by omega⟩).isLt
  have h2 := z.c.isLt
  simp only [step]
  have hlast : ¬ (L.r - 1 + 1 < L.r) := by omega
  simp only [hlast, dif_neg, not_false_eq_true]
  split_ifs with h
  · simp; omega
  · simp only [Fin.val_one]
    omega

lemma xv_lt (z : State b L.r) (i : ℕ) : xv b L z i ≤ b - 1 := by
  unfold xv
  split_ifs
  · have := (z.x ⟨i, by omega⟩).isLt; omega
  · omega

lemma shift_sum (f g : ℕ → ℕ) (N d : ℕ) (hg : ∀ i < N, g i = f (i + 1)) (hgN : g N = d) :
    b * (∑ i ∈ Finset.range (N + 1), g i * b ^ i) + f 0 =
      (∑ i ∈ Finset.range (N + 1), f i * b ^ i) + d * b ^ (N + 1) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ', hgN]
  have : ∑ i ∈ Finset.range N, g i * b ^ i = ∑ i ∈ Finset.range N, f (i + 1) * b ^ i :=
    Finset.sum_congr rfl (fun i hi => by rw [hg i (Finset.mem_range.mp hi)])
  rw [this, mul_add, Finset.mul_sum]
  have h2 : ∑ i ∈ Finset.range N, b * (f (i + 1) * b ^ i) =
      ∑ i ∈ Finset.range N, f (i + 1) * b ^ (i + 1) :=
    Finset.sum_congr rfl (fun i _ => by ring)
  rw [h2]
  simp only [pow_zero, mul_one]
  ring

lemma K_step (z : State b L.r) :
    b * Kval b L (step b L z) = Kval b L z + modulus b L * xv b L (step b L z) (L.r - 1) := by
  have hs := L.hs
  have hsr := L.hsr
  set d := xv b L (step b L z) (L.r - 1)
  have hA : b * Aval b L (step b L z) + xv b L z 0 = Aval b L z + d * b ^ L.r := by
    unfold Aval
    have e : L.r = (L.r - 1) + 1 := by omega
    rw [e]
    apply shift_sum
    · intro i hi; exact xv_step_lt b L z i (by omega)
    · rfl
  have hB : b * Bval b L (step b L z) + xv b L z (L.r - L.s) = Bval b L z + d * b ^ L.s := by
    unfold Bval
    have e : L.s = (L.s - 1) + 1 := by omega
    rw [e]
    have := shift_sum b (fun i => xv b L z (L.r - ((L.s - 1) + 1) + i))
      (fun i => xv b L (step b L z) (L.r - ((L.s - 1) + 1) + i)) (L.s - 1) d
      (by intro i hi; rw [xv_step_lt b L z _ (by omega)]; congr 1)
      (by simp only [d]; congr 1; omega)
    simpa using this
  have hc := xv_step_last b L z
  unfold Kval
  unfold modulus
  have hpos : 1 ≤ b ^ L.r := Nat.one_le_pow _ _ (by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h; exact (z.x ⟨0, by omega⟩).elim0
    · exact h)
  have : modulus b L = b ^ L.r + b ^ L.s - 1 := rfl
  zify [show 1 ≤ b ^ L.r + b ^ L.s by omega]
  zify at hA hB hc
  nlinarith [hA, hB, hc]

lemma b_pos (z : State b L.r) : 0 < b := by
  have hs := L.hs
  have hsr := L.hsr
  rcases Nat.eq_zero_or_pos b with h | h
  · subst h; exact (z.x ⟨0, by omega⟩).elim0
  · exact h

lemma geom_ok (N : ℕ) : (∑ i ∈ Finset.range N, (b - 1) * b ^ i) + 1 = b ^ N ∨ b = 0 := by
  rcases Nat.eq_zero_or_pos b with h | h
  · exact Or.inr h
  left
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have : (∑ i ∈ Finset.range N, (b - 1) * b ^ i) + (b - 1) * b ^ N + 1 =
        ((∑ i ∈ Finset.range N, (b - 1) * b ^ i) + 1) + (b - 1) * b ^ N := by ring
    rw [this, ih]
    cases b with
    | zero => omega
    | succ b => simp; ring

lemma A_le (z : State b L.r) : Aval b L z + 1 ≤ b ^ L.r := by
  have hb := b_pos b L z
  rcases geom_ok b L.r with h | h
  · rw [← h]
    have : Aval b L z ≤ ∑ i ∈ Finset.range L.r, (b - 1) * b ^ i :=
      Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (xv_lt b L z i))
    omega
  · omega

lemma B_le (z : State b L.r) : Bval b L z + 1 ≤ b ^ L.s := by
  have hb := b_pos b L z
  rcases geom_ok b L.s with h | h
  · rw [← h]
    have : Bval b L z ≤ ∑ i ∈ Finset.range L.s, (b - 1) * b ^ i :=
      Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (xv_lt b L z _))
    omega
  · omega

lemma K_lt_of_ne_top (hb : 2 ≤ b) (z : State b L.r) (hz : z ≠ topSeed b L.r hb) :
    Kval b L z < modulus b L := by
  have hA := A_le b L z
  have hB := B_le b L z
  have hc := z.c.isLt
  unfold Kval modulus
  by_cases hc1 : z.c.val = 1
  · -- some digit is not b - 1
    have : ∃ i : Fin L.r, (z.x i).val ≠ b - 1 := by
      by_contra hcon
      push Not at hcon
      apply hz
      cases z with
      | mk x c =>
        unfold topSeed
        congr
        · funext i; exact Fin.ext (hcon i)
        · exact Fin.ext hc1
    obtain ⟨i, hi⟩ := this
    have hlt : Aval b L z < ∑ j ∈ Finset.range L.r, (b - 1) * b ^ j := by
      apply Finset.sum_lt_sum
      · intro j _; exact Nat.mul_le_mul_right _ (xv_lt b L z j)
      · refine ⟨i.val, Finset.mem_range.mpr i.isLt, ?_⟩
        apply Nat.mul_lt_mul_of_pos_right
        · unfold xv; rw [dif_pos i.isLt]
          have := (z.x i).isLt
          have : (z.x ⟨i.val, i.isLt⟩) = z.x i := rfl
          omega
        · exact Nat.pow_pos (by omega)
    rcases geom_ok b L.r with h | h
    · omega
    · omega
  · omega

lemma K_step_lt (z : State b L.r) (h : Kval b L z < modulus b L) :
    Kval b L (step b L z) < modulus b L := by
  have hb := b_pos b L z
  have e := K_step b L z
  have hd := xv_lt b L (step b L z) (L.r - 1)
  by_contra hcon
  push Not at hcon
  have h1 : b * modulus b L ≤ b * Kval b L (step b L z) := Nat.mul_le_mul_left _ hcon
  have h2 : modulus b L * xv b L (step b L z) (L.r - 1) ≤ modulus b L * (b - 1) :=
    Nat.mul_le_mul_left _ hd
  have h3 : modulus b L * (b - 1) + modulus b L = b * modulus b L := by
    cases b with
    | zero => omega
    | succ b => simp; ring
  omega

lemma K_zero_iff (hb : 2 ≤ b) (z : State b L.r) : Kval b L z = 0 ↔ z = zeroSeed b L.r hb := by
  constructor
  · intro h
    unfold Kval Aval at h
    have hA : ∀ i ∈ Finset.range L.r, xv b L z i * b ^ i = 0 :=
      Finset.sum_eq_zero_iff.mp (by omega)
    cases z with
    | mk x c =>
      unfold zeroSeed
      congr
      · funext i
        have := hA i.val (Finset.mem_range.mpr i.isLt)
        unfold xv at this
        rw [dif_pos i.isLt] at this
        have hp : 0 < b ^ i.val := Nat.pow_pos (by omega)
        apply Fin.ext
        simp only
        rcases Nat.mul_eq_zero.mp this with h' | h'
        · exact h'
        · omega
      · apply Fin.ext; simp only at h ⊢; simp; omega
  · rintro rfl
    unfold Kval Aval Bval xv zeroSeed
    simp

lemma K_zero_step (z : State b L.r) (h : Kval b L z = 0) : Kval b L (step b L z) = 0 := by
  have hb := b_pos b L z
  have e := K_step b L z
  have hc := xv_step_last b L z
  have hK : Kval b L z = 0 := h
  unfold Kval Aval Bval at h
  have hA : ∀ i ∈ Finset.range L.r, xv b L z i * b ^ i = 0 :=
    Finset.sum_eq_zero_iff.mp (by omega)
  have hs := L.hs
  have hsr := L.hsr
  have z0 : xv b L z 0 = 0 := by
    have := hA 0 (Finset.mem_range.mpr (by omega)); simpa using this
  have zp : xv b L z (L.r - L.s) = 0 := by
    have := hA (L.r - L.s) (Finset.mem_range.mpr (by omega))
    rcases Nat.mul_eq_zero.mp this with h' | h'
    · exact h'
    · exact absurd h' (Nat.pow_pos hb).ne'
  have hd : xv b L (step b L z) (L.r - 1) = 0 := by omega
  rw [hd, hK, mul_zero, add_zero] at e
  rcases Nat.mul_eq_zero.mp e with h' | h'
  · omega
  · exact h'

end CarryRNGSol

namespace CarryRNGSol

lemma out_succ (b : ℕ) (L : Lags) (z : State b L.r) (t : ℕ) :
    out b L z (L.r + t + 1) = xv b L ((step b L)^[t + 1] z) (L.r - 1) := by
  have hs := L.hs
  have hsr := L.hsr
  unfold out xv
  rw [dif_neg (by omega), dif_pos (by omega)]
  congr 3
  omega

lemma Kt_rec (b : ℕ) (L : Lags) (z : State b L.r) (t : ℕ) :
    b * Kval b L ((step b L)^[t + 1] z) =
      Kval b L ((step b L)^[t] z) + modulus b L * out b L z (L.r + t + 1) := by
  rw [out_succ, Function.iterate_succ_apply']
  exact K_step b L _

lemma Kt_lt (b : ℕ) (L : Lags) (hb : 2 ≤ b) (z : State b L.r) (hz : z ≠ topSeed b L.r hb)
    (t : ℕ) : Kval b L ((step b L)^[t] z) < modulus b L := by
  induction t with
  | zero => exact K_lt_of_ne_top b L hb z hz
  | succ t ih => rw [Function.iterate_succ_apply']; exact K_step_lt b L _ ih

lemma Kt_cong (b : ℕ) (L : Lags) (hb : 2 ≤ b) (z : State b L.r) (hz : z ≠ topSeed b L.r hb)
    (t u : ℕ) : (b ^ u * Kval b L ((step b L)^[t + u] z)) % modulus b L =
      Kval b L ((step b L)^[t] z) := by
  induction u with
  | zero => simp only [pow_zero, one_mul, Nat.add_zero]; exact Nat.mod_eq_of_lt (Kt_lt b L hb z hz t)
  | succ u ih =>
    rw [pow_succ, show t + (u + 1) = (t + u) + 1 by omega, mul_assoc, Kt_rec, mul_add,
      show b ^ u * (modulus b L * out b L z (L.r + (t + u) + 1)) =
        modulus b L * (b ^ u * out b L z (L.r + (t + u) + 1)) by ring,
      Nat.add_mul_mod_self_left]
    exact ih

end CarryRNGSol

open CarryRNGSol in
theorem solution (b : ℕ) (L : Lags) (hb : 2 ≤ b) (z : State b L.r)
    (htop : z ≠ topSeed b L.r hb) (C : ℕ) :
    ∃ k : ℕ, k < modulus b L ∧ (0 < k ↔ z ≠ zeroSeed b L.r hb) ∧
      ∀ n : ℕ, L.r + 1 ≤ n → n ≤ C → out b L z n = digit b (modulus b L) k (C + 1 - n) := by
  refine ⟨Kval b L ((step b L)^[C - L.r] z), Kt_lt b L hb z htop _, ?_, ?_⟩
  · constructor
    · intro hk hz
      have h0 : ∀ t, Kval b L ((step b L)^[t] z) = 0 := by
        intro t
        induction t with
        | zero => exact (K_zero_iff b L hb z).mpr hz
        | succ t ih => rw [Function.iterate_succ_apply']; exact K_zero_step b L _ ih
      rw [h0] at hk; exact lt_irrefl 0 hk
    · intro hz
      apply Nat.pos_of_ne_zero
      intro hk
      have := Kt_cong b L hb z htop 0 (C - L.r)
      rw [Nat.zero_add, hk, mul_zero, Nat.zero_mod] at this
      exact hz ((K_zero_iff b L hb z).mp (by simpa using this.symm))
  · intro n hn1 hn2
    obtain ⟨t, rfl⟩ : ∃ t, n = L.r + t + 1 := ⟨n - L.r - 1, by omega⟩
    have hm : 0 < modulus b L := by
      have := Kt_lt b L hb z htop 0; omega
    unfold digit
    have e1 : C + 1 - (L.r + t + 1) - 1 = C - (L.r + t + 1) := by omega
    have e2 : C - L.r = (t + 1) + (C - (L.r + t + 1)) := by omega
    rw [e1, e2, Kt_cong b L hb z htop (t + 1), Kt_rec, Nat.add_mul_div_left _ _ hm,
      Nat.div_eq_of_lt (Kt_lt b L hb z htop t), Nat.zero_add]
