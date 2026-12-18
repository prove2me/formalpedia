-- Prove2me | solution 1 for Han2026Stern.thm_intro
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T06:10:18.579483+00:00
-- url     : https://prove2.me/submissions/2762aa19-4909-4bf3-839d-c1bdacdf007d

import Theorems.hex_8f.hex_d1.Thm_Han2026Stern_thm_A
import Theorems.hex_83.hex_b9.Thm_Han2026Stern_prop_psi
import Theorems.hex_e7.hex_44.Thm_Han2026Stern_coro_parity
import Theorems.hex_e3.hex_fd.Thm_Han2026Stern_psi_mahler
import Theorems.hex_12.hex_c0.Thm_Han2026Stern_psi_values

open Han2026Stern Polynomial Finset Matrix

noncomputable section

namespace SternGap

private abbrev R := ZMod 4
local instance : Nontrivial R := ⟨0, 1, by decide⟩
private def s (i : ℕ) : R := psi i

private theorem low : s 0 = 1 ∧ s 1 = 3 ∧ s 2 = 0 ∧ s 3 = 2 ∧ s 4 = 2 := by
  have h := psi_values
  norm_num [List.range_succ] at h
  simp [s, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1]; decide

private theorem pair2 (n : ℕ) : s (2*n+2) = -s (2*n) - s (2*n+1) := by
  have h := psi_mahler (2*n+2)
  rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
    show 2*n+2-1 = 2*n+1 by omega, Nat.add_sub_cancel] at h
  have eq : psi (2*n+2) = -psi (2*n) - psi (2*n+1) := by omega
  simp [s, eq]

private theorem step3 (n : ℕ) : s (2*n+3) = s (2*n) + s n := by
  have h := psi_mahler (2*n+3)
  have h' := psi_mahler (2*n+2)
  rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega),
    Nat.add_sub_cancel, Nat.mul_div_cancel_left n (by decide),
    show 2*n+3-1 = 2*n+2 by omega, show 2*n+3-2 = 2*n+1 by omega] at h
  rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
    show 2*n+2-1 = 2*n+1 by omega, Nat.add_sub_cancel] at h'
  have eq : psi (2*n+3) = psi (2*n) + psi n := by omega
  simp [s, eq]

private theorem step4 (n : ℕ) : s (2*n+4) = s (2*n+1) - s n := by
  have a := pair2 (n+1)
  rw [show 2*(n+1) = 2*n+2 by omega, show 2*n+2+1 = 2*n+3 by omega, step3, pair2] at a
  change s (2*n+2+2) = _
  grind

private theorem octave (n : ℕ) :
    s (8*n) = s (4*n) - s (2*n) - s (4*n+1) ∧ s (8*n+1) = -s (8*n) := by
  induction n with
  | zero => simp [low.1, low.2.1]; decide
  | succ n ih =>
    rw [show 8*(n+1) = 8*n+8 by omega, show 4*(n+1) = 4*n+4 by omega,
      show 2*(n+1) = 2*n+2 by omega]
    have h2_2 := pair2 n
    have h4_2 : s (4*n+2) = -s (4*n) - s (4*n+1) := by
      simpa only [show 2*(2*n) = 4*n by omega] using pair2 (2*n)
    have h4_3 : s (4*n+3) = s (4*n) + s (2*n) := by
      simpa only [show 2*(2*n) = 4*n by omega] using step3 (2*n)
    have h4_4 : s (4*n+4) = s (4*n+1) - s (2*n) := by
      simpa only [show 2*(2*n) = 4*n by omega] using step4 (2*n)
    have h4_5 : s (4*n+5) = s (4*n+2) + s (2*n+1) := by
      simpa only [show 2*(2*n+1) = 4*n+2 by omega] using step3 (2*n+1)
    have h8_2 : s (8*n+2) = -s (8*n) - s (8*n+1) := by
      simpa only [show 2*(4*n) = 8*n by omega] using pair2 (4*n)
    have h8_3 : s (8*n+3) = s (8*n) + s (4*n) := by
      simpa only [show 2*(4*n) = 8*n by omega] using step3 (4*n)
    have h8_4 : s (8*n+4) = s (8*n+1) - s (4*n) := by
      simpa only [show 2*(4*n) = 8*n by omega] using step4 (4*n)
    have h8_5 : s (8*n+5) = s (8*n+2) + s (4*n+1) := by
      simpa only [show 2*(4*n+1) = 8*n+2 by omega] using step3 (4*n+1)
    have h8_6 : s (8*n+6) = s (8*n+3) - s (4*n+1) := by
      simpa only [show 2*(4*n+1) = 8*n+2 by omega] using step4 (4*n+1)
    have h8_7 : s (8*n+7) = s (8*n+4) + s (4*n+2) := by
      simpa only [show 2*(4*n+2) = 8*n+4 by omega] using step3 (4*n+2)
    have h8_8 : s (8*n+8) = s (8*n+5) - s (4*n+2) := by
      simpa only [show 2*(4*n+2) = 8*n+4 by omega] using step4 (4*n+2)
    have h8_9 : s (8*n+9) = s (8*n+6) + s (4*n+3) := by
      simpa only [show 2*(4*n+3) = 8*n+6 by omega] using step3 (4*n+3)
    grind only

private def M (f : ℕ → R) : R[X] →ₗ[R] R :=
  Polynomial.lsum fun i => LinearMap.mul R R (f i)

private theorem mono (f : ℕ → R) (i : ℕ) (r : R) : M f (monomial i r) = f i * r := by
  simp [M, Polynomial.lsum_apply, sum_monomial_index]

private theorem me (f : ℕ → R) (q : R[X]) (d : ℕ) :
    M f (X ^ d * expand R 2 q) = M (fun i => f (2*i+d)) q := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, mul_add, map_add, ha, hb, map_add]
  | monomial n c =>
    rw [expand_monomial, ← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_add,
      C_mul_X_pow_eq_monomial, mono, mono, mul_comm n, add_comm d]

private theorem mx (f : ℕ → R) (q : R[X]) (d : ℕ) :
    M f (X ^ d * q) = M (fun i => f (i+d)) q := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [mul_add, map_add, ha, hb, map_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_add,
      C_mul_X_pow_eq_monomial, mono, C_mul_X_pow_eq_monomial, mono, add_comm d]

private theorem mf_add (f g : ℕ → R) (q : R[X]) :
    M (fun i => f i + g i) q = M f q + M g q := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, ha, hb, map_add, map_add]; ring
  | monomial n c => rw [mono, mono, mono, add_mul]

private theorem mf_two (f : ℕ → R) (q : R[X]) :
    M (fun i => 2 * f i) q = 2 * M f q := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, ha, hb, map_add, mul_add]
  | monomial n c => rw [mono, mono, mul_assoc]

private theorem mf_zero (q : R[X]) : M (fun _ => 0) q = 0 := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | monomial n c => rw [mono, zero_mul]

private def p : R[X] := X ^ 2 + X ^ 3 + X ^ 4
private abbrev e := expand R 2
private def av (n : ℕ) := s (n+4)
private def bv (n : ℕ) := s (2*n+4)
private def cv (n : ℕ) := s (4*n+4)
private def fv (n : ℕ) := s (2*n+2)
private def gv (n : ℕ) := s (4*n+2)
private def ℓ (k : ℕ) (q : R[X]) := 2 * M (fun i => s (i + k)) q

private def r (f : ℕ → R) (n : ℕ) := f (2*n+2) + f (2*n+3) + f (2*n+4)
private def t (f : ℕ → R) (n : ℕ) :=
  f (2*n+4) + f (2*n+5) + f (2*n+6) + (f (2*n+5) + f (2*n+6) + f (2*n+7)) +
    (f (2*n+6) + f (2*n+7) + f (2*n+8))

private theorem em (f : ℕ → R) (x : R[X]) : M f (e x) = M (fun i => f (2*i)) x := by
  simpa using me f x 0

private theorem pm (f : ℕ → R) (x : R[X]) : M f (p * e x) = M (r f) x := by
  unfold r
  simp only [p, e, add_mul, map_add, me, mf_add]

private theorem qm (f : ℕ → R) (x : R[X]) : M f (p ^ 2 * e x) = M (t f) x := by
  have h : p ^ 2 = X ^ 4 + X ^ 5 + X ^ 6 + (X ^ 5 + X ^ 6 + X ^ 7) +
      (X ^ 6 + X ^ 7 + X ^ 8) := by unfold p; ring
  unfold t
  simp only [h, e, add_mul, map_add, me, mf_add]

set_option maxHeartbeats 1800000 in
private theorem scalar (n : ℕ) :
    t av n = av n ∧
    t bv n = 0 ∧
    t cv n = 2*bv n ∧
    2*r bv n = 2*bv n ∧
    2*r cv n = 0 ∧
    2*r fv n = 2*fv n+2*bv n ∧
    2*r gv n = 2*fv n ∧
    2*gv (2*n) = 0 ∧
    2*cv (2*n) = 2*cv n ∧
    cv (4*n) = cv (2*n)+2*cv n ∧
    2*s (2*n) = 2*s n+2*bv n+2*fv n ∧
    2*s (2*n+1) = 2*s (2*n)+2*fv n ∧
    2*s (2*n+3) = 2*bv n+2*fv n := by
  have h8_0 := (octave n).1
  have h8_1 := (octave n).2
  have h16_0 : s (16*n) = s (8*n) - s (4*n) - s (8*n+1) := by
    simpa only [show 8*(2*n) = 16*n by omega, show 4*(2*n) = 8*n by omega,
      show 2*(2*n) = 4*n by omega] using (octave (2*n)).1
  have h16_1 : s (16*n+1) = -s (16*n) := by
    simpa only [show 8*(2*n) = 16*n by omega] using (octave (2*n)).2
  have h2_2 := pair2 n
  have h2_3 := step3 n
  have h2_4 := step4 n
  have h2_5 : s (2*n+5) = s (2*n+2) + s (n+1) := by
    simpa only [show 2*(n+1) = 2*n+2 by omega] using step3 (n+1)
  have h2_6 : s (2*n+6) = s (2*n+3) - s (n+1) := by
    simpa only [show 2*(n+1) = 2*n+2 by omega] using step4 (n+1)
  have h2_7 : s (2*n+7) = s (2*n+4) + s (n+2) := by
    simpa only [show 2*(n+2) = 2*n+4 by omega] using step3 (n+2)
  have h2_8 : s (2*n+8) = s (2*n+5) - s (n+2) := by
    simpa only [show 2*(n+2) = 2*n+4 by omega] using step4 (n+2)
  have h2_9 : s (2*n+9) = s (2*n+6) + s (n+3) := by
    simpa only [show 2*(n+3) = 2*n+6 by omega] using step3 (n+3)
  have h2_10 : s (2*n+10) = s (2*n+7) - s (n+3) := by
    simpa only [show 2*(n+3) = 2*n+6 by omega] using step4 (n+3)
  have h2_11 : s (2*n+11) = s (2*n+8) + s (n+4) := by
    simpa only [show 2*(n+4) = 2*n+8 by omega] using step3 (n+4)
  have h2_12 : s (2*n+12) = s (2*n+9) - s (n+4) := by
    simpa only [show 2*(n+4) = 2*n+8 by omega] using step4 (n+4)
  have h4_2 : s (4*n+2) = -s (4*n) - s (4*n+1) := by
    simpa only [show 2*(2*n) = 4*n by omega] using pair2 (2*n)
  have h4_3 : s (4*n+3) = s (4*n) + s (2*n) := by
    simpa only [show 2*(2*n) = 4*n by omega] using step3 (2*n)
  have h4_4 : s (4*n+4) = s (4*n+1) - s (2*n) := by
    simpa only [show 2*(2*n) = 4*n by omega] using step4 (2*n)
  have h4_5 : s (4*n+5) = s (4*n+2) + s (2*n+1) := by
    simpa only [show 2*(2*n+1) = 4*n+2 by omega] using step3 (2*n+1)
  have h4_6 : s (4*n+6) = s (4*n+3) - s (2*n+1) := by
    simpa only [show 2*(2*n+1) = 4*n+2 by omega] using step4 (2*n+1)
  have h4_7 : s (4*n+7) = s (4*n+4) + s (2*n+2) := by
    simpa only [show 2*(2*n+2) = 4*n+4 by omega] using step3 (2*n+2)
  have h4_8 : s (4*n+8) = s (4*n+5) - s (2*n+2) := by
    simpa only [show 2*(2*n+2) = 4*n+4 by omega] using step4 (2*n+2)
  have h4_9 : s (4*n+9) = s (4*n+6) + s (2*n+3) := by
    simpa only [show 2*(2*n+3) = 4*n+6 by omega] using step3 (2*n+3)
  have h4_10 : s (4*n+10) = s (4*n+7) - s (2*n+3) := by
    simpa only [show 2*(2*n+3) = 4*n+6 by omega] using step4 (2*n+3)
  have h4_11 : s (4*n+11) = s (4*n+8) + s (2*n+4) := by
    simpa only [show 2*(2*n+4) = 4*n+8 by omega] using step3 (2*n+4)
  have h4_12 : s (4*n+12) = s (4*n+9) - s (2*n+4) := by
    simpa only [show 2*(2*n+4) = 4*n+8 by omega] using step4 (2*n+4)
  have h4_13 : s (4*n+13) = s (4*n+10) + s (2*n+5) := by
    simpa only [show 2*(2*n+5) = 4*n+10 by omega] using step3 (2*n+5)
  have h4_14 : s (4*n+14) = s (4*n+11) - s (2*n+5) := by
    simpa only [show 2*(2*n+5) = 4*n+10 by omega] using step4 (2*n+5)
  have h4_15 : s (4*n+15) = s (4*n+12) + s (2*n+6) := by
    simpa only [show 2*(2*n+6) = 4*n+12 by omega] using step3 (2*n+6)
  have h4_16 : s (4*n+16) = s (4*n+13) - s (2*n+6) := by
    simpa only [show 2*(2*n+6) = 4*n+12 by omega] using step4 (2*n+6)
  have h4_17 : s (4*n+17) = s (4*n+14) + s (2*n+7) := by
    simpa only [show 2*(2*n+7) = 4*n+14 by omega] using step3 (2*n+7)
  have h4_18 : s (4*n+18) = s (4*n+15) - s (2*n+7) := by
    simpa only [show 2*(2*n+7) = 4*n+14 by omega] using step4 (2*n+7)
  have h4_20 : s (4*n+20) = s (4*n+17) - s (2*n+8) := by
    simpa only [show 2*(2*n+8) = 4*n+16 by omega] using step4 (2*n+8)
  have h8_2 : s (8*n+2) = -s (8*n) - s (8*n+1) := by
    simpa only [show 2*(4*n) = 8*n by omega] using pair2 (4*n)
  have h8_3 : s (8*n+3) = s (8*n) + s (4*n) := by
    simpa only [show 2*(4*n) = 8*n by omega] using step3 (4*n)
  have h8_4 : s (8*n+4) = s (8*n+1) - s (4*n) := by
    simpa only [show 2*(4*n) = 8*n by omega] using step4 (4*n)
  have h8_5 : s (8*n+5) = s (8*n+2) + s (4*n+1) := by
    simpa only [show 2*(4*n+1) = 8*n+2 by omega] using step3 (4*n+1)
  have h8_6 : s (8*n+6) = s (8*n+3) - s (4*n+1) := by
    simpa only [show 2*(4*n+1) = 8*n+2 by omega] using step4 (4*n+1)
  have h8_7 : s (8*n+7) = s (8*n+4) + s (4*n+2) := by
    simpa only [show 2*(4*n+2) = 8*n+4 by omega] using step3 (4*n+2)
  have h8_8 : s (8*n+8) = s (8*n+5) - s (4*n+2) := by
    simpa only [show 2*(4*n+2) = 8*n+4 by omega] using step4 (4*n+2)
  have h8_9 : s (8*n+9) = s (8*n+6) + s (4*n+3) := by
    simpa only [show 2*(4*n+3) = 8*n+6 by omega] using step3 (4*n+3)
  have h8_10 : s (8*n+10) = s (8*n+7) - s (4*n+3) := by
    simpa only [show 2*(4*n+3) = 8*n+6 by omega] using step4 (4*n+3)
  have h8_11 : s (8*n+11) = s (8*n+8) + s (4*n+4) := by
    simpa only [show 2*(4*n+4) = 8*n+8 by omega] using step3 (4*n+4)
  have h8_12 : s (8*n+12) = s (8*n+9) - s (4*n+4) := by
    simpa only [show 2*(4*n+4) = 8*n+8 by omega] using step4 (4*n+4)
  have h8_13 : s (8*n+13) = s (8*n+10) + s (4*n+5) := by
    simpa only [show 2*(4*n+5) = 8*n+10 by omega] using step3 (4*n+5)
  have h8_14 : s (8*n+14) = s (8*n+11) - s (4*n+5) := by
    simpa only [show 2*(4*n+5) = 8*n+10 by omega] using step4 (4*n+5)
  have h8_15 : s (8*n+15) = s (8*n+12) + s (4*n+6) := by
    simpa only [show 2*(4*n+6) = 8*n+12 by omega] using step3 (4*n+6)
  have h8_16 : s (8*n+16) = s (8*n+13) - s (4*n+6) := by
    simpa only [show 2*(4*n+6) = 8*n+12 by omega] using step4 (4*n+6)
  have h8_17 : s (8*n+17) = s (8*n+14) + s (4*n+7) := by
    simpa only [show 2*(4*n+7) = 8*n+14 by omega] using step3 (4*n+7)
  have h8_18 : s (8*n+18) = s (8*n+15) - s (4*n+7) := by
    simpa only [show 2*(4*n+7) = 8*n+14 by omega] using step4 (4*n+7)
  have h8_19 : s (8*n+19) = s (8*n+16) + s (4*n+8) := by
    simpa only [show 2*(4*n+8) = 8*n+16 by omega] using step3 (4*n+8)
  have h8_20 : s (8*n+20) = s (8*n+17) - s (4*n+8) := by
    simpa only [show 2*(4*n+8) = 8*n+16 by omega] using step4 (4*n+8)
  have h8_21 : s (8*n+21) = s (8*n+18) + s (4*n+9) := by
    simpa only [show 2*(4*n+9) = 8*n+18 by omega] using step3 (4*n+9)
  have h8_22 : s (8*n+22) = s (8*n+19) - s (4*n+9) := by
    simpa only [show 2*(4*n+9) = 8*n+18 by omega] using step4 (4*n+9)
  have h8_23 : s (8*n+23) = s (8*n+20) + s (4*n+10) := by
    simpa only [show 2*(4*n+10) = 8*n+20 by omega] using step3 (4*n+10)
  have h8_24 : s (8*n+24) = s (8*n+21) - s (4*n+10) := by
    simpa only [show 2*(4*n+10) = 8*n+20 by omega] using step4 (4*n+10)
  have h8_25 : s (8*n+25) = s (8*n+22) + s (4*n+11) := by
    simpa only [show 2*(4*n+11) = 8*n+22 by omega] using step3 (4*n+11)
  have h8_26 : s (8*n+26) = s (8*n+23) - s (4*n+11) := by
    simpa only [show 2*(4*n+11) = 8*n+22 by omega] using step4 (4*n+11)
  have h8_27 : s (8*n+27) = s (8*n+24) + s (4*n+12) := by
    simpa only [show 2*(4*n+12) = 8*n+24 by omega] using step3 (4*n+12)
  have h8_28 : s (8*n+28) = s (8*n+25) - s (4*n+12) := by
    simpa only [show 2*(4*n+12) = 8*n+24 by omega] using step4 (4*n+12)
  have h8_29 : s (8*n+29) = s (8*n+26) + s (4*n+13) := by
    simpa only [show 2*(4*n+13) = 8*n+26 by omega] using step3 (4*n+13)
  have h8_30 : s (8*n+30) = s (8*n+27) - s (4*n+13) := by
    simpa only [show 2*(4*n+13) = 8*n+26 by omega] using step4 (4*n+13)
  have h8_32 : s (8*n+32) = s (8*n+29) - s (4*n+14) := by
    simpa only [show 2*(4*n+14) = 8*n+28 by omega] using step4 (4*n+14)
  have h8_33 : s (8*n+33) = s (8*n+30) + s (4*n+15) := by
    simpa only [show 2*(4*n+15) = 8*n+30 by omega] using step3 (4*n+15)
  have h8_36 : s (8*n+36) = s (8*n+33) - s (4*n+16) := by
    simpa only [show 2*(4*n+16) = 8*n+32 by omega] using step4 (4*n+16)
  have h16_4 : s (16*n+4) = s (16*n+1) - s (8*n) := by
    simpa only [show 2*(8*n) = 16*n by omega] using step4 (8*n)
  simp only [t, r, av, bv, cv, fv, gv, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
  norm_num only [Nat.reduceMul, Nat.reduceAdd]
  simp only [*]
  clear h16_4 h16_1 h16_0 h8_36 h8_33 h8_32 h8_30 h8_29 h8_28 h8_27 h8_26 h8_25 h8_24
    h8_23 h8_22 h8_21 h8_20 h8_19 h8_18 h8_17 h8_16 h8_15 h8_14 h8_13 h8_12 h8_11 h8_10
    h8_9 h8_8 h8_7 h8_6 h8_5 h8_4 h8_3 h8_2 h8_1 h8_0 h4_20 h4_18 h4_17 h4_16 h4_15 h4_14
    h4_13 h4_12 h4_11 h4_10 h4_9 h4_8 h4_7 h4_6 h4_5 h4_4 h4_3 h4_2 h2_12 h2_11 h2_10
    h2_9 h2_8 h2_7 h2_6 h2_5 h2_4 h2_3 h2_2
  repeat' apply And.intro
  all_goals grind only

private theorem qa (x : R[X]) : M av (p^2 * e x) = M av x := by
  have hh : t av = av := funext fun n => (scalar n).1
  rw [qm, hh]

private theorem qb (x : R[X]) : M bv (p^2 * e x) = 0 := by
  have hh : t bv = (fun n => 0) := funext fun n => (scalar n).2.1
  rw [qm, hh, mf_zero]

private theorem qc (x : R[X]) : M cv (p^2 * e x) = 2*M bv x := by
  have hh : t cv = (fun n => 2*bv n) := funext fun n => (scalar n).2.2.1
  rw [qm, hh, mf_two]

private theorem pb (x : R[X]) : 2*M bv (p * e x) = 2*M bv x := by
  have hh : (fun n => 2*r bv n) = (fun n => 2*bv n) := funext fun n => (scalar n).2.2.2.1
  rw [pm, ← mf_two, hh, mf_two]

private theorem pc (x : R[X]) : 2*M cv (p * e x) = 0 := by
  have hh : (fun n => 2*r cv n) = (fun n => 0) := funext fun n => (scalar n).2.2.2.2.1
  rw [pm, ← mf_two, hh, mf_zero]

private theorem pf (x : R[X]) : 2*M fv (p * e x) = 2*M fv x+2*M bv x := by
  have hh : (fun n => 2*r fv n) = (fun n => 2*fv n+2*bv n) := funext fun n => (scalar n).2.2.2.2.2.1
  rw [pm, ← mf_two, hh, mf_add, mf_two, mf_two]

private theorem pg (x : R[X]) : 2*M gv (p * e x) = 2*M fv x := by
  have hh : (fun n => 2*r gv n) = (fun n => 2*fv n) := funext fun n => (scalar n).2.2.2.2.2.2.1
  rw [pm, ← mf_two, hh, mf_two]

private theorem eg (x : R[X]) : 2*M gv (e x) = 0 := by
  have hh : (fun n => 2*gv (2*n)) = (fun n => 0) := funext fun n => (scalar n).2.2.2.2.2.2.2.1
  rw [em, ← mf_two, hh, mf_zero]

private theorem ec (x : R[X]) : 2*M cv (e x) = 2*M cv x := by
  have hh : (fun n => 2*cv (2*n)) = (fun n => 2*cv n) := funext fun n => (scalar n).2.2.2.2.2.2.2.2.1
  rw [em, ← mf_two, hh, mf_two]

private theorem eb (x : R[X]) : M bv (e x) = M cv x := by
  rw [em]
  have h : (fun n => bv (2*n)) = cv := by funext n; unfold bv cv; rw [← mul_assoc]; rfl
  rw [h]

private theorem ea (x : R[X]) : M av (e x) = M bv x := em av x

private theorem ef (x : R[X]) : M fv (e x) = M gv x := by
  rw [em]
  have h : (fun n => fv (2*n)) = gv := by funext n; unfold fv gv; rw [← mul_assoc]; rfl
  rw [h]

private theorem sqb (x : R[X]) : 2*M bv (x^2) = 2*M cv x := by
  induction x using Polynomial.induction_on' with
  | add x y hx hy =>
    rw [show (x+y)^2 = x^2+y^2+(x*y+x*y) by ring]
    simp only [map_add]
    grind only
  | monomial n c =>
    rw [sq, monomial_mul_monomial, mono, mono, ← two_mul]
    have h : bv (2*n) = cv n := by unfold bv cv; rw [← mul_assoc]; rfl
    rw [h]
    exact (show ∀ a b : R, 2*(a*(b*b)) = 2*(a*b) by decide) _ _

private theorem sqc (x : R[X]) : M cv (e (x^2)) = M cv (x^2) + 2*M cv x := by
  induction x using Polynomial.induction_on' with
  | add x y hx hy =>
    rw [show (x+y)^2 = x^2+y^2+(x*y+x*y) by ring]
    simp only [map_add]
    have := ec (x*y)
    grind only
  | monomial n c =>
    rw [sq, monomial_mul_monomial, expand_monomial, mono, mono, mono, ← two_mul,
      show 2*n*2 = 4*n by omega, (scalar n).2.2.2.2.2.2.2.2.2.1]
    have h := (show ∀ a b : R, 2*(a*(b*b)) = 2*(a*b) by decide) (cv n) c
    grind only

private def Aux (x : R[X]) : Prop :=
  2*M bv x = 0 ∧ 2*M cv x = 0 ∧ 2*M fv x = 0 ∧ 2*M gv x = 0

private theorem aux_add {x y : R[X]} (hx : Aux x) (hy : Aux y) : Aux (x+y) := by
  simp only [Aux, map_add] at *
  grind only

private theorem aux_e {x : R[X]} (hx : Aux x) : Aux (e x) := by
  unfold Aux at *
  rw [eb, ec, ef, eg]
  grind only

private theorem aux_p {x : R[X]} (hx : Aux x) : Aux (p * e x) := by
  unfold Aux at *
  rw [pb, pc, pf, pg]
  grind only

private def Quad (x y : R[X]) : Prop :=
  M av (x^2) = 2 ∧ M bv ((x+y)^2) = 2 ∧ M cv ((x+y)^2) + 2*M bv (x*y) = 2

private theorem quad_step {x y : R[X]} (hx : Aux x) (hy : Aux y) (h : Quad x y) :
    Quad (e (x+y)) (p * e y) ∧ Quad (p * e x) (e (x+y)) := by
  have aux (z : R[X]) (hz : Aux z) (hm : 2*M bv ((x+y)*z) = 2*M bv (x*y)) :
      M bv ((e (x+y)+p*e z)^2) = 2 ∧
      M cv ((e (x+y)+p*e z)^2) + 2*M bv (e (x+y)*(p*e z)) = 2 := by
    rw [show (e (x+y)+p*e z)^2 = e ((x+y)^2)+p^2*e (z^2)+
          (p*e ((x+y)*z)+p*e ((x+y)*z)) by rw [map_pow, map_pow, map_mul]; ring,
        show e (x+y)*(p*e z) = p*e ((x+y)*z) by rw [map_mul]; ring]
    simp only [map_add, eb, qb, qc, sqc]
    have hp := pb ((x+y)*z)
    have ht := pc ((x+y)*z)
    have hq := sqb z
    have hu := (aux_add hx hy).2.1
    unfold Quad Aux at *
    grind only
  have hhx := aux x hx (by rw [add_mul, ← sq, mul_comm y x, map_add, mul_add, sqb, hx.2.1, zero_add])
  have hhy := aux y hy (by rw [add_mul, ← sq, map_add, mul_add, sqb, hy.2.1, add_zero])
  refine ⟨⟨?_, hhy⟩, ⟨?_, ?_⟩⟩
  · rw [← map_pow, ea]; exact h.2.1
  · rw [mul_pow, ← map_pow, qa]; exact h.1
  · rw [add_comm (p * e x), mul_comm (p * e x)]; exact hhx

private theorem le0 {x : R[X]} (h : Aux x) : ℓ 0 (e x) = ℓ 0 x := by
  have hh : (fun n => 2*s (2*n)) = (fun n => 2*s n+2*bv n+2*fv n) := funext fun n => (scalar n).2.2.2.2.2.2.2.2.2.2.1
  simp only [ℓ, Nat.add_zero, em]
  rw [← mf_two, hh, mf_add, mf_add, mf_two, mf_two, mf_two, h.1, h.2.2.1, add_zero, add_zero]

private theorem le1 {x : R[X]} (h : Aux x) : ℓ 1 (e x) = ℓ 0 x := by
  have hh : (fun n => 2*s (2*n+1)) = (fun n => 2*s (2*n)+2*fv n) := funext fun n => (scalar n).2.2.2.2.2.2.2.2.2.2.2.1
  rw [← le0 h]
  simp only [ℓ, Nat.add_zero, em]
  rw [← mf_two, hh, mf_add, mf_two, mf_two, h.2.2.1, add_zero]

private theorem le3 {x : R[X]} (h : Aux x) : ℓ 3 (e x) = 0 := by
  have hh : (fun n => 2*s (2*n+3)) = (fun n => 2*bv n+2*fv n) := funext fun n => (scalar n).2.2.2.2.2.2.2.2.2.2.2.2
  simp only [ℓ, em]
  rw [← mf_two, hh, mf_add, mf_two, mf_two, h.1, h.2.2.1, add_zero]

private theorem even3 (k : ℕ) (x : R[X]) :
    ℓ (2*k) (e x) + ℓ (2*k+1) (e x) + ℓ (2*k+2) (e x) = 0 := by
  have hh : (fun i => s (2*i+2*k) + s (2*i+(2*k+1)) + s (2*i+(2*k+2))) =
      (fun _ => 0) := by
    funext i
    rw [← add_assoc, ← add_assoc, ← mul_add, pair2]
    ring
  simp only [ℓ, em]
  rw [← mul_add, ← mul_add, ← mf_add, ← mf_add, hh, mf_zero, mul_zero]

private theorem odd3 (k : ℕ) (x : R[X]) :
    ℓ (2*k+1) (e x) + ℓ (2*k+2) (e x) + ℓ (2*k+3) (e x) = ℓ k x := by
  have hh : (fun i => s (2*i+(2*k+1)) + s (2*i+(2*k+2)) + s (2*i+(2*k+3))) =
      (fun i => s (i+k)) := by
    funext i
    simp only [← Nat.add_assoc, ← Nat.mul_add, pair2, step3]
    ring
  simp only [ℓ, em]
  rw [← mul_add, ← mul_add, ← mf_add, ← mf_add, hh]

private theorem lp (k : ℕ) (x : R[X]) :
    ℓ k (p * e x) = ℓ (k+2) (e x) + ℓ (k+3) (e x) + ℓ (k+4) (e x) := by
  simp only [ℓ, p, add_mul, map_add, mx, mul_add, Nat.add_assoc]
  rw [Nat.add_comm 2 k, Nat.add_comm 3 k, Nat.add_comm 4 k]

private theorem peven (k : ℕ) (x : R[X]) : ℓ (2*k) (p * e x) = 0 := by
  rw [lp]; convert even3 (k+1) x using 1; ring_nf

private theorem podd (k : ℕ) (x : R[X]) : ℓ (2*k+1) (p * e x) = ℓ (k+1) x := by
  rw [lp]; convert odd3 (k+1) x using 1; ring_nf

private def Ortho (n : ℕ) (x : R[X]) : Prop :=
  ℓ 1 x = 2 ∧ ∀ j, 2 ≤ j → j ≤ 4*n+4 → ℓ j x = 0

private theorem ortho_p {n : ℕ} {x : R[X]} (h : Ortho n x) : Ortho (2*n+1) (p*e x) := by
  refine ⟨(podd 0 x).trans h.1, ?_⟩
  intro j hj hj'
  rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [show j = 2*k by omega, peven]
  · rw [hk, podd, h.2 (k+1) (by omega) (by omega)]

private theorem ortho_e {n : ℕ} {x : R[X]} (ha : Aux x) (h0 : ℓ 0 x = 2)
    (h : ∀ j, 1 ≤ j → j ≤ 4*n → ℓ j x = 0) : Ortho (2*n) (e x) := by
  refine ⟨(le1 ha).trans h0, ?_⟩
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hl hu
    by_cases h2 : j = 2
    · subst j; unfold ℓ; rw [em]; exact ha.2.2.1
    by_cases h3 : j = 3
    · subst j; exact le3 ha
    rcases Nat.even_or_odd j with ⟨k,hk⟩ | ⟨k,hk⟩
    · have hh := even3 (k-1) x
      rw [ih _ (by omega) (by omega) (by omega), ih _ (by omega) (by omega) (by omega),
        show 2*(k-1)+2 = j by omega, zero_add, zero_add] at hh
      exact hh
    · have hh := odd3 (k-1) x
      rw [ih _ (by omega) (by omega) (by omega), ih _ (by omega) (by omega) (by omega),
        show 2*(k-1)+3 = j by omega, zero_add, zero_add, h _ (by omega) (by omega)] at hh
      exact hh

private def Good (n : ℕ) (x y : R[X]) : Prop :=
  x.Monic ∧ x.natDegree = 4*n ∧ (y = 0 ∨ y.natDegree + 4 ≤ 4*n) ∧
  Aux x ∧ Aux y ∧ Quad x y ∧ ℓ 0 x + ℓ 0 y = 2 ∧ Ortho n x ∧
  (0 < n → Ortho (n-1) y)

private theorem base : Good 0 1 0 := by
  have h1 (f : ℕ → R) : M f 1 = f 0 := by simpa using mono f 0 1
  refine ⟨monic_one, by simp, Or.inl rfl, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, by omega⟩
  all_goals try simp [Aux, Quad, ℓ, h1, av, bv, cv, fv, gv, low.1, low.2.1, low.2.2.1,
    low.2.2.2.2] <;> decide
  intro j hl hu
  interval_cases j <;> simp [ℓ, h1, low.2.2.1, low.2.2.2.1, low.2.2.2.2] <;> decide

private theorem deg_p : p.Monic ∧ p.natDegree = 4 := by
  have hl : (X^2 + X^3 : R[X]).natDegree < 4 := by compute_degree!
  have hd : (X^2 + X^3 : R[X]).degree < (X^4 : R[X]).degree := by
    rw [degree_X_pow]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hl)
  exact ⟨(monic_X_pow _).add_of_right hd, by rw [p, natDegree_add_eq_right_of_degree_lt hd, natDegree_X_pow]⟩

private theorem next {n : ℕ} {x y : R[X]} (h : Good n x y) :
    (0 < n → Good (2*n) (e (x+y)) (p*e y)) ∧ Good (2*n+1) (p*e x) (e (x+y)) := by
  obtain ⟨hm, hd, hy, hx, hy', hq, hl, ho, ho'⟩ := h
  have hsum : ℓ 0 (x+y) = 2 := by simpa only [ℓ, map_add, mul_add] using hl
  have hu : Ortho (2*n) (e (x+y)) := by
    apply ortho_e (aux_add hx hy') hsum
    intro j hj hj'
    specialize ho' (by omega)
    have hh : ℓ j (x+y) = ℓ j x + ℓ j y := by simp [ℓ, mul_add]
    rw [hh]
    by_cases h1 : j = 1
    · rw [h1, ho.1, ho'.1]; decide
    rw [ho.2 _ (by omega) (by omega), ho'.2 _ (by omega) (by omega), add_zero]
  have hdxy : (x+y).Monic ∧ (x+y).natDegree = 4*n := by
    rcases hy with rfl | hy
    · simpa using And.intro hm hd
    have ht : y.degree < x.degree := by
      rw [degree_eq_natDegree hm.ne_zero, hd]
      exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (show y.natDegree < 4*n by omega))
    exact ⟨hm.add_of_left ht, (natDegree_add_eq_left_of_degree_lt ht).trans hd⟩
  have hde : (e (x+y)).natDegree = 8*n := by rw [natDegree_expand, hdxy.2]; ring
  have hep : ℓ 0 (e (x+y)) = 2 := (le0 (aux_add hx hy')).trans hsum
  have hpx : (p*e x).natDegree = 8*n+4 := by
    rw [deg_p.1.natDegree_mul (hm.expand (by decide)), deg_p.2, natDegree_expand, hd]; ring
  constructor
  · intro hn
    refine ⟨hdxy.1.expand (by decide), by rw [hde]; ring, Or.inr ?_, aux_e (aux_add hx hy'),
      aux_p hy', (quad_step hx hy' hq).1, by rw [hep, peven 0, add_zero], hu, fun _ => ?_⟩
    · apply le_trans (Nat.add_le_add_right natDegree_mul_le _)
      rw [deg_p.2, natDegree_expand]
      rcases hy with rfl | hy
      · simp; omega
      omega
    · rw [show 2*n-1=2*(n-1)+1 by omega]; exact ortho_p (ho' hn)
  · refine ⟨deg_p.1.mul (hm.expand (by decide)), by rw [hpx]; ring, Or.inr (by omega),
      aux_p hx, aux_e (aux_add hx hy'), (quad_step hx hy' hq).2,
      by rw [hep, peven 0, zero_add], ortho_p ho, fun _ => ?_⟩
    simpa using hu

private theorem good_exists (n : ℕ) : ∃ x y, Good n x y := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · exact ⟨1, 0, hn.symm ▸ base⟩
    obtain ⟨x,y,h⟩ := ih (n/2) (by omega)
    rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
    · rw [show n/2 = k by omega] at h
      rw [show n = 2*k by omega]
      exact ⟨_, _, (next h).1 (by omega)⟩
    · rw [show n/2 = k by omega] at h
      rw [hk]
      exact ⟨_, _, (next h).2⟩

private theorem reduce_det {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (hs : A.transpose = A) (v : Fin (n+1) → R) (hv : v (Fin.last n) = 1)
    (hprev : 2 * (A.submatrix Fin.castSucc Fin.castSucc).det = 2)
    (hk : ∀ i, 2 * (A *ᵥ v) i = 0) (hq : v ⬝ᵥ (A *ᵥ v) = 2) : A.det = 2 := by
  let N := A.submatrix Fin.castSucc Fin.castSucc
  let l := Fin.last n
  let u : Fin (n+1) → R := fun i => A.adjugate l i
  have hu : 2 * u l = 2 := by
    simp only [u, l, Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last,
      pow_add, ← mul_pow, neg_mul_neg, one_mul, one_pow]
    exact hprev
  have hc (i : Fin n) : (A *ᵥ u) i.castSucc = 0 := by
    have h := congrArg (fun B : Matrix (Fin (n+1)) (Fin (n+1)) R => B l i.castSucc)
      (Matrix.adjugate_mul A)
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, l,
      if_neg (Fin.castSucc_ne_last i).symm, smul_zero] at h
    rw [← hs, Matrix.mulVec, dotProduct]
    simp only [Matrix.transpose_apply, u, l]
    simpa only [mul_comm] using h
  let d := (2 : R) • (u - v)
  have hd : d (Fin.last n) = 0 := by
    change 2 * (u l - v (Fin.last n)) = 0
    rw [mul_sub, hu, hv, mul_one, sub_self]
  have hd' : N *ᵥ (fun i => d i.castSucc) = 0 := by
    funext i
    have h : (A *ᵥ d) i.castSucc = 0 := by
      simp only [d, Matrix.mulVec_smul, Matrix.mulVec_sub, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, mul_sub, hc, hk, mul_zero, sub_self]
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hd, mul_zero, add_zero] at h
    exact h
  have hNd : N.det * N.det = 1 :=
    (show ∀ x : R, 2*x=2 → x*x=1 by decide) _ hprev
  have hd0 : d = 0 := by
    have h := congrArg (fun w => N.adjugate *ᵥ w) hd'
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_zero] at h
    have ht := congrArg (fun w => N.det • w) h
    simp only [smul_smul, hNd, one_smul, smul_zero] at ht
    funext i
    exact Fin.lastCases hd (fun j => congrFun ht j) i
  have he : u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ v) := by
    apply Finset.sum_congr rfl
    intro i _
    exact (show ∀ x y z : R, 2*(x-y)=0 → 2*z=0 → x*z=y*z by decide)
      _ _ _ (congrFun hd0 i) (hk i)
  change (A.adjugate *ᵥ (A *ᵥ v)) (Fin.last n) = _ at he
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul, hv, mul_one, hq] at he
  exact he

private theorem moment_fin {n : ℕ} (f : ℕ → R) (x : R[X]) (hd : x.natDegree < n) :
    M f x = ∑ i : Fin n, f i.val * x.coeff i.val := by
  conv_lhs => rw [x.as_sum_range' n hd, map_sum]
  simp only [mono]
  exact (Fin.sum_univ_eq_sum_range (fun i => f i * x.coeff i) n).symm

private theorem moment_sq {n : ℕ} (x : R[X]) (hd : x.natDegree < n) :
    M s (x^2) = ∑ i : Fin n, x.coeff i.val * ∑ j : Fin n, s (i.val+j.val) * x.coeff j.val := by
  have h : x = ∑ i : Fin n, monomial i.val (x.coeff i.val) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => monomial i (x.coeff i))]
    exact x.as_sum_range' _ hd
  conv_lhs => rw [sq, h]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, monomial_mul_monomial, mono]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem gap (n : ℕ) : (hankel psi (4*n+3) : R) = 2 := by
  obtain ⟨x,y,hx,hd,_,_,_,hq,_,ho,_⟩ := good_exists n
  let q := X ^ 2 * x
  have hm : q.Monic := (monic_X_pow _).mul hx
  have hdeg : q.natDegree = 4*n+2 := by
    rw [show q = X^2*x from rfl, (monic_X_pow _).natDegree_mul hx, hd, natDegree_X_pow, add_comm]
  let A := Matrix.of fun i j : Fin (4*n+3) => s (i.val+j.val)
  let v := fun i : Fin (4*n+3) => q.coeff i.val
  have hdq : q.natDegree < 4*n+3 := by omega
  rw [hankel, Int.cast_det]
  change A.det = 2
  apply reduce_det (n := 4*n+2) A _ v
  · change q.coeff (4*n+2) = 1
    rw [← hdeg]; exact hm
  · have hp := (coro_parity (4*n+2)).mpr (by omega)
    have hu : 2*(hankel psi (4*n+2) : R) = 2 := by
      obtain ⟨t,ht⟩ := hp
      rw [ht]; push_cast; grind only
    rw [hankel, Int.cast_det] at hu
    exact hu
  · intro i
    have hh := ho.2 (2+i.val) (by omega) (by omega)
    have hf : (fun j => s (j+(2+i.val))) = (fun j => s (i.val+(j+2))) := by
      funext j; rw [show j+(2+i.val) = i.val+(j+2) by omega]
    rw [ℓ, hf, ← mx (fun j => s (i.val+j)) x 2, moment_fin _ q hdq] at hh
    exact hh
  · have hh : M s (q^2) = 2 := by
      rw [show q^2 = X^4*x^2 by dsimp [q]; ring, mx]
      exact hq.1
    rw [moment_sq q hdq] at hh
    exact hh
  · ext i j; simp [A, Nat.add_comm]

end SternGap

end

open SternGap

theorem solution (n : ℕ) (hn : 2 ≤ n) :
    hankel stern n ≠ 0 ∧
      padicValInt 2 (hankel stern n) = if n % 4 = 1 then n - 1 else n - 2 := by
  split_ifs with h
  · obtain ⟨m,hm⟩ : ∃ m, n-2 = 4*m+3 := ⟨(n-2)/4, by omega⟩
    have hc := gap m
    rw [← hm] at hc
    have hh : hankel psi (n-2) ≡ 2 [ZMOD 4] :=
      (ZMod.intCast_eq_intCast_iff _ _ 4).mp (by simpa using hc)
    rw [Int.ModEq] at hh
    have hnz : hankel psi (n-2) ≠ 0 := by omega
    have hv : padicValInt 2 (hankel psi (n-2)) = 1 := by
      obtain ⟨a,ha⟩ : (2 : ℤ) ∣ hankel psi (n-2) := by omega
      have hodd : ¬ ((2 : ℕ) : ℤ) ∣ a := by omega
      rw [ha, padicValInt.mul (by decide) (by omega), padicValInt.eq_zero_of_not_dvd hodd,
        add_zero]
      exact padicValInt.self (by decide)
    have hp : padicValInt 2 ((2 : ℤ) ^ (n - 2)) = n - 2 := by simp [padicValInt]
    have hs : padicValInt 2 ((-1 : ℤ) ^ (n - 1)) = 0 := by simp [padicValInt]
    rw [prop_psi n hn]
    have hsign : (-1 : ℤ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hpow : (2 : ℤ) ^ (n - 2) ≠ 0 := by positivity
    exact ⟨mul_ne_zero (mul_ne_zero hsign hpow) hnz, by
      rw [padicValInt.mul (mul_ne_zero hsign hpow) hnz, padicValInt.mul hsign hpow, hs, hp, hv]
      omega⟩
  · exact thm_A n hn h
