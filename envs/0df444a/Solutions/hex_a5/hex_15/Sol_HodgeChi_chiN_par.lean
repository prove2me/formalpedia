-- Prove2me | solution 1 for HodgeChi.chiN_par
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:05:33.960807+00:00
-- url     : https://prove2.me/submissions/93845c63-4650-4855-ad23-b256198f6ebc

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
section
namespace HodgeChi
private theorem idem2 : ∀ x : ZMod 2, x * x = x := by decide
private theorem pow_eq_self (x : ZMod 2) (j : ℕ) (hj : 1 ≤ j) : x ^ j = x := by
  induction j with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; ring
    · rw [pow_succ, ih hk, idem2]
private theorem neg_one_cast : (-1 : ZMod 2) = 1 := by decide
private theorem chiN_mod2 (n : ℕ) (d : Int) :
    ((chiN n d : Int) : ZMod 2)
      = (d : ZMod 2) * ∑ j ∈ Finset.Icc 1 (n + 1), ((n + 2).choose (j + 1) : ZMod 2) := by
  unfold chiN
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [neg_one_cast, one_pow, one_mul, pow_eq_self (d : ZMod 2) j hj1]
  ring
private theorem S_formula (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 (n + 1), (n + 2).choose (j + 1) = 2 ^ (n + 2) - (n + 3) := by
  have hsum : ∑ i ∈ Finset.range (n + 3), (n + 2).choose i = 2 ^ (n + 2) :=
    Nat.sum_range_choose (n + 2)
  have hreindex : ∑ j ∈ Finset.Icc 1 (n + 1), (n + 2).choose (j + 1)
      = ∑ i ∈ Finset.Icc 2 (n + 2), (n + 2).choose i := by
    apply Finset.sum_nbij' (fun j => j + 1) (fun i => i - 1) <;> intros <;> simp_all <;> omega
  rw [hreindex]
  have hsplit : Finset.range (n + 3) = insert 0 (insert 1 (Finset.Icc 2 (n + 2))) := by
    ext x; simp [Finset.mem_range, Finset.mem_Icc]; omega
  rw [hsplit] at hsum
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hsum
  simp [Nat.choose_zero_right, Nat.choose_one_right] at hsum
  omega
private theorem S_par_si_n_impar (n : ℕ) (himpar : Odd n) :
    (∑ j ∈ Finset.Icc 1 (n + 1), ((n + 2).choose (j + 1) : ZMod 2)) = 0 := by
  rw [show (∑ j ∈ Finset.Icc 1 (n + 1), ((n + 2).choose (j + 1) : ZMod 2))
      = ((∑ j ∈ Finset.Icc 1 (n + 1), (n + 2).choose (j + 1) : ℕ) : ZMod 2) from by
    push_cast; ring]
  rw [ZMod.natCast_eq_zero_iff_even, S_formula]
  have hle : n + 3 ≤ 2 ^ (n + 2) := by
    have := Nat.lt_two_pow_self (n := n + 2)
    omega
  rw [Nat.even_sub hle]
  have hn3 : Even (n + 3) := by obtain ⟨k, hk⟩ := himpar; exact ⟨k + 2, by omega⟩
  constructor
  · intro _; exact hn3
  · intro _; exact ⟨2 ^ (n + 1), by ring⟩
end HodgeChi
end

set_option autoImplicit true
open HodgeChi
namespace HodgeChi
theorem _root_.solution (n : ℕ) (himpar : Odd n) (d : Int) : (2 : Int) ∣ chiN n d := by
  have h2 : ((2 : ℕ) : Int) ∣ chiN n d := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, chiN_mod2, S_par_si_n_impar n himpar, mul_zero]
  exact_mod_cast h2
end HodgeChi
