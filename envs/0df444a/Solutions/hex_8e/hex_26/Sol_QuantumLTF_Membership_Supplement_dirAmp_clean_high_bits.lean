-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.dirAmp_clean_high_bits
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-04T10:07:37.878815+00:00
-- url     : https://prove2.me/submissions/c9fa6cc8-30a2-45b6-bac8-806008f46fa1

import Mathlib
import Definitions.hex_d4.hex_79.Def_QuantumLTF_Membership_Supplement_dirAmp

set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership.Supplement
private lemma bits_value (b k : ℕ) (hk : k < 2^b) :
    bitsToNat (natToBits b k) = k := by
  rw [← bitsEquivFin_apply]
  simp [natToBits,Nat.mod_eq_of_lt hk]

private lemma bits_zero_prefix (a b k : ℕ) (hk : k < 2^b) :
    natToBits (a+b) k = Fin.append (fun _ : Fin a => false) (natToBits b k) := by
  have hk' : k < 2^(a+b) := hk.trans_le (by
    rw [pow_add]
    have h : (1:ℕ) ≤ 2^a := Nat.two_pow_pos a
    simpa using Nat.mul_le_mul_right (2^b) h)
  apply (bitsEquivFin (a+b)).injective
  apply Fin.ext
  rw [bitsEquivFin_apply,bitsEquivFin_apply,bits_value _ _ hk']
  calc
    k = bitsToNat (natToBits b k) := (bits_value b k hk).symm
    _ = _ := by
      unfold bitsToNat
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left,Fin.append_right,Bool.false_eq_true,if_false,Finset.sum_const_zero,zero_add]
      apply Finset.sum_congr rfl
      intro i _
      have hx : a+b-1-(Fin.natAdd a i).val = b-1-i.val := by rw [Fin.val_natAdd]; omega
      rw [hx]

open Classical in
theorem solution
    {n : ℕ} (a b : ℕ) (hn : n ≤ 2^b)
    (w : EuclideanSpace ℝ (Fin n)) (high : Qubits a) (low : Qubits b) :
    dirAmp (a+b) w (Fin.append high low) =
      if high = (fun _ : Fin a => false) then dirAmp b w low else 0 := by
  classical
  have he (i : Fin n) : natToBits (a+b) i = Fin.append (fun _ : Fin a => false) (natToBits b i) :=
    bits_zero_prefix a b i (i.isLt.trans_le hn)
  have hlo (i : Fin n) :
      Fin.append high low = natToBits (a+b) i → low = natToBits b i := by
    intro h
    rw [he] at h
    funext j
    simpa only [Fin.append_right] using congrFun h (Fin.natAdd a j)
  have hhi (i : Fin n) :
      Fin.append high low = natToBits (a+b) i → high = (fun _ : Fin a => false) := by
    intro h
    rw [he] at h
    funext j
    simpa only [Fin.append_left] using congrFun h (j.castAdd b)
  by_cases h : high = (fun _ : Fin a => false)
  · rw [if_pos h]
    unfold dirAmp
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : low = natToBits b i
    · have hh : Fin.append high low = natToBits (a+b) i := by rw [h,hi,he]
      rw [if_pos hi,if_pos hh]
    · rw [if_neg hi,if_neg (fun hh => hi (hlo i hh))]
  · rw [if_neg h]
    unfold dirAmp
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg (fun hh => h (hhi i hh))]
