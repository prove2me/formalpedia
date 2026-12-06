-- Prove2me | solution 1 for ssc_d1_hermite_scaled_subset
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:53.706423+00:00
-- url     : https://prove2.me/submissions/9aab8622-0c7a-4187-bd8b-d5993b7ad36d

import Definitions.hex_8c.hex_3f.Def_SscIntegerRecovery
import Theorems.hex_c6.hex_ca.Thm_ssc_d1_hermite_partial_sums
open Ssc Ssc.D1 Ssc.D1.RationalJet

private theorem scaledValue {D : ℕ} (x : ℚ) (den : x.den∣D) : (scaled D x : ℚ)=x*D := by
  have numerator : x*(x.den:ℚ)=x.num := (eq_div_iff (by exact_mod_cast x.den_nz)).mp x.num_div_den.symm
  have exactDiv : (x.den:ℚ)*((D/x.den:ℕ):ℚ)=D := by exact_mod_cast Nat.mul_div_cancel' den
  simp only [scaled,Int.cast_mul,Int.cast_natCast]
  rw [←numerator,mul_assoc,exactDiv]

theorem solution {a : ℕ} (b : Grid a) (u M p : ℕ) (data : ∀ t : Grid a, ℕ → ZMod (2^nodePrecision u M p t))
    (A : Finset (Grid a × Fin (((3*M+u-1)/u)*u))) :
    let D := sharedDen a u M
    let v := A.sum (fun x => gridTerm b u M p data x.1 x.2.val)
    (subtotal b u M p data A:ℚ)=v*D ∧ subtotal b u M p data A=scaled D v := by
  let D := sharedDen a u M
  let f := fun x : Grid a × Fin (((3*M+u-1)/u)*u) => gridTerm b u M p data x.1 x.2.val
  have allParts := ssc_d1_hermite_partial_sums b u M p data
  have stable (B : Finset (Grid a × Fin (((3*M+u-1)/u)*u))) : (B.sum f).den∣D := (allParts B).1
  have each (x) : (f x).den∣D := by simpa using stable {x}
  have eq : (subtotal b u M p data A:ℚ)=A.sum f*(D:ℚ) := by
    unfold subtotal
    rw [Int.cast_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun x _=>scaledValue (f x) (each x))
  exact ⟨eq,Int.cast_injective (α:=ℚ) (eq.trans (scaledValue (A.sum f) (stable A)).symm)⟩
