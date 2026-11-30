-- Prove2me | solution 1 for MatSemiBurnside.numerical_bound
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T15:21:06.689407+00:00
-- url     : https://prove2.me/submissions/f775055b-859f-476c-94ae-7235014fc1e6

import Definitions.hex_18.hex_23.Def_MatSemiBurnside_F
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace MatSemiBurnside

/-- **The numerical bound.** Guttenberg, Lhote, Shirmohammadi, Worrell, *Burnside Problems for Matrix Semigroup Quotients
with Applications to Border Complexity*, STOC 2027 submission (held version, sha256 1bc61d4e…), Appendix B, proof of Theorem 1, p.31: "We now verify the stated
numerical bound. Put Kr = Mr + 1 and A = (N + 3)m². [...] Iterating d − 1 times and using Kd ≤ N + 1
gives |⟨X⟩/∼| ≤ K1 ≤ [√A (N + 1)]^((2h+1)^(d−1)) ≤ [m(N + 1)²]^((2^(d+3)+1)^(d−1)) = Fd(N, m), where
the last inequality uses √(N + 3) ≤ N + 1 for N ≥ 1. This also covers the case d = 1, when no
induction step is needed."

The arithmetic part of the argument: natural numbers M_1, …, M_d with M_d ≤ N that satisfy the
recurrence (10) for 1 ≤ r < d have K_1 = M_1 + 1 ≤ F_d(N, m).

**Formalization Note.** `M : ℕ → ℕ` is read only at 1 ≤ r ≤ d. h = 2^(d+2), t = m(M_{r+1} + 1). -/
theorem _root_.solution (d m N : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m) (hN : 1 ≤ N) (M : ℕ → ℕ)
    (hMd : M d ≤ N)
    (hrec : ∀ r, 1 ≤ r → r < d →
      M r ≤ M (r + 1) + (M (r + 1) + 1) *
        (1 + m * (M (r + 1) + 1) + N * (m * (M (r + 1) + 1)) ^ 2) ^ (2 ^ (d + 2))) :
    M 1 + 1 ≤ F d N m := by
  let B := m * (N + 1) ^ 2
  let s := 2 ^ (d + 2)
  let c := 2 ^ (d + 3) + 1
  let W (r : ℕ) := (N + 1) * m * (M r + 1)
  have hs : 0 < s := by dsimp [s]; positivity
  have hc : 2 * s + 1 = c := by
    change 2 * 2 ^ (d + 2) + 1 = 2 ^ (d + 3) + 1
    exact congrArg (fun x : ℕ => x + 1) ((Nat.mul_comm _ _).trans (pow_succ 2 (d + 2)).symm)
  have H (r : ℕ) (hr : 1 ≤ r) (hrd : r < d) : W r ≤ W (r + 1) ^ c := by
    let U := m * (M (r + 1) + 1)
    let A := 1 + U + N * U ^ 2
    have hU : 1 ≤ U := by
      have : 0 < U := by dsimp [U]; positivity
      omega
    have hUsq : U ≤ U ^ 2 := by
      simpa [pow_two] using Nat.mul_le_mul_left U hU
    have honesq : 1 ≤ U ^ 2 := hU.trans hUsq
    have hN' : N + 3 ≤ (N + 1) ^ 2 := by
      have hp := Nat.mul_le_mul_left (N + 1) (show 2 ≤ N + 1 by omega)
      nlinarith only [hp, hN]
    have hA : A + 1 ≤ W (r + 1) ^ 2 := by
      calc
        A + 1 ≤ (N + 3) * U ^ 2 := by dsimp [A]; nlinarith only [hUsq, honesq]
        _ ≤ (N + 1) ^ 2 * U ^ 2 := Nat.mul_le_mul_right _ hN'
        _ = _ := by dsimp [U, W]; ring
    have hpow : 1 + A ^ s ≤ W (r + 1) ^ (2 * s) := by
      rw [pow_mul]
      have hlt : A ^ s < (A + 1) ^ s := Nat.pow_lt_pow_left (by omega) (by omega)
      exact (by omega : 1 + A ^ s ≤ (A + 1) ^ s).trans (Nat.pow_le_pow_left hA s)
    have hR : M r ≤ M (r + 1) + (M (r + 1) + 1) * A ^ s := hrec r hr hrd
    have hstep : M r + 1 ≤ (M (r + 1) + 1) * (1 + A ^ s) := by
      nlinarith only [hR]
    calc
      W r ≤ W (r + 1) * (1 + A ^ s) := by simpa [W, mul_assoc] using Nat.mul_le_mul_left ((N + 1) * m) hstep
      _ ≤ W (r + 1) * W (r + 1) ^ (2 * s) := Nat.mul_le_mul_left _ hpow
      _ = W (r + 1) ^ c := by rw [← hc, pow_succ, mul_comm]
  have hbound (j : ℕ) (hj : j ≤ d - 1) : W (d - j) ≤ B ^ (c ^ j) := by
    induction j with
    | zero =>
      simpa [W, B, pow_two, mul_comm, mul_left_comm, mul_assoc] using
        Nat.mul_le_mul_left ((N + 1) * m) (Nat.succ_le_succ hMd)
    | succ j ih =>
      have hi := ih (by omega)
      have hstep := H (d - (j + 1)) (by omega) (by omega)
      rw [show d - (j + 1) + 1 = d - j by omega] at hstep
      calc
        W (d - (j + 1)) ≤ W (d - j) ^ c := hstep
        _ ≤ (B ^ (c ^ j)) ^ c := Nat.pow_le_pow_left hi c
        _ = B ^ (c ^ (j + 1)) := by
          rw [← pow_mul]
          exact congrArg (fun x : ℕ => B ^ x) (pow_succ c j).symm
  have hb := hbound (d - 1) le_rfl
  rw [show d - (d - 1) = 1 by omega] at hb
  calc
    M 1 + 1 ≤ W 1 := by
      have hpos : 0 < (N + 1) * m := by positivity
      simpa [W] using Nat.mul_le_mul_right (M 1 + 1) (show 1 ≤ (N + 1) * m by omega)
    _ ≤ F d N m := hb


end MatSemiBurnside
