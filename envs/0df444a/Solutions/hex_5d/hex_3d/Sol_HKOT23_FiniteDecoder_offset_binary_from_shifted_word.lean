-- Prove2me | solution 1 for HKOT23.FiniteDecoder.offset_binary_from_shifted_word
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-08T19:11:50.795641+00:00
-- url     : https://prove2.me/submissions/f2aa0f24-ba3e-486f-a57c-c30a09098405

import Mathlib
import Definitions.hex_6b.hex_d9.Def_Section5Verified_HermiteWordCircuit
import Definitions.hex_94.hex_b3.Def_QuantumLTF_Membership_fpVal

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Membership HermiteWordCircuit.Prefix

private theorem valueLE_sum {m : ℕ} (u : Fin m → Bool) :
    valueLE u = ∑ i : Fin m, 2^i.val * digit (u i) := by
  induction m with
  | zero => simp [valueLE]
  | succ m ih =>
      rw [valueLE, ih, Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring

private theorem valueLE_reverse {m : ℕ} (u : Fin m → Bool) :
    bitsToNat (u ∘ Fin.rev) = valueLE u := by
  rw [valueLE_sum, bitsToNat]
  refine Fintype.sum_equiv Fin.revPerm _ _ ?_
  intro i
  change (if u i.rev then 2^(m-1-i.val) else 0) = 2^(i.rev.val)*digit (u i.rev)
  rw [Fin.val_rev]
  cases u i.rev <;> simp [digit, Nat.sub_sub, Nat.add_comm]

theorem solution (m f : ℕ) (u : Fin (m+2) → Bool) (a : ℤ)
    (hlo : -(2:ℤ)^m ≤ a) (hu : signedValue u = a + (2:ℤ)^m) :
    fpVal (m+1) f (fun i => u i.rev.succ) = (a:ℝ)/(2:ℝ)^f := by
  let v : Fin (m+1) → Bool := fun i => u i.succ
  have H := valueLE_reverse v
  have hnum : (valueLE v:ℤ) = a + (2:ℤ)^m := by
    have H' : (if u 0 then -(valueLE v:ℤ) else (valueLE v:ℤ)) =
        a + (2:ℤ)^m := hu
    cases t : u 0 with
    | false => simpa [t] using H'
    | true =>
        simp only [t, Bool.true_eq, if_true] at H'
        have hv : 0 ≤ (valueLE v:ℤ) := Int.natCast_nonneg _
        omega
  unfold fpVal
  rw [show bitsToNat (fun i : Fin (m+1) => u i.rev.succ) = valueLE v from H, pow_succ]
  have hR : (valueLE v:ℝ) = (a:ℝ)+(2:ℝ)^m := by exact_mod_cast hnum
  rw [hR]
  congr 1
  ring
