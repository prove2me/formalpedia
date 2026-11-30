-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.pauli_eq_tensor_XYZ
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:18:59.408497+00:00
-- url     : https://prove2.me/submissions/2b3fe60a-d24d-48a6-b1aa-eb6274cd7621

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
open Matrix
namespace QuantumOnePCA369.PauliPCA.XYaux
open QuantumOnePCA369.PauliPCA
lemma I_pow_mod (k : ℕ) : Complex.I ^ (k % 4) = Complex.I ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]
lemma iPow_add (a b : ZMod 4) : iPow (a + b) = iPow a * iPow b := by
  unfold iPow
  rw [ZMod.val_add, I_pow_mod, pow_add]
lemma iPow_zero : iPow 0 = 1 := by simp [iPow]
lemma iPow_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    iPow (∑ i ∈ s, f i) = ∏ i ∈ s, iPow (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iPow_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, iPow_add, ih]
def tauQ (a b : ZMod 2) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  if a = 0 then (if b = 0 then 1 else pauliZ) else (if b = 0 then pauliX else pauliY)
lemma h2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
lemma iPow_bitprod (a b : ZMod 2) :
    iPow ((a.val : ZMod 4) * (b.val : ZMod 4)) = if a = 1 ∧ b = 1 then Complex.I else 1 := by
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl
  · rw [iPow, show (((0 : ZMod 2).val : ZMod 4) * ((0 : ZMod 2).val : ZMod 4)).val = 0 from by decide]; simp
  · rw [iPow, show (((0 : ZMod 2).val : ZMod 4) * ((1 : ZMod 2).val : ZMod 4)).val = 0 from by decide]; simp
  · rw [iPow, show (((1 : ZMod 2).val : ZMod 4) * ((0 : ZMod 2).val : ZMod 4)).val = 0 from by decide]; simp
  · rw [iPow, show (((1 : ZMod 2).val : ZMod 4) * ((1 : ZMod 2).val : ZMod 4)).val = 1 from by decide]; simp
lemma e10 : (1 : ZMod 2) = 0 + 1 := by decide
lemma e01 : (0 : ZMod 2) = 1 + 1 := by decide
lemma n10 : (1 : ZMod 2) ≠ 0 := by decide
lemma n01 : (0 : ZMod 2) ≠ 1 := by decide
lemma sgn0 : sgn 0 = 1 := by simp [sgn]
lemma sgn1 : sgn 1 = -1 := by simp [sgn, show (1 : ZMod 2).val = 1 from rfl]
lemma site (a b : ZMod 2) :
    iPow ((a.val : ZMod 4) * (b.val : ZMod 4)) • pauliXZ a b = tauQ a b := by
  rw [iPow_bitprod]
  ext i j
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;>
  rcases h2 i with rfl | rfl <;> rcases h2 j with rfl | rfl <;>
  simp [tauQ, pauliXZ, pauliX, pauliZ, pauliY, Matrix.mul_apply, sgn0, sgn1] <;> decide
theorem pauli_eq_tensor {n : ℕ} (x z : Bits n) :
    pauli x z = tensorQ (fun j => tauQ (x j) (z j)) := by
  ext a b
  simp only [pauli, tensorQ, Matrix.smul_apply, smul_eq_mul, dot4]
  rw [iPow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← site]
  rfl
end QuantumOnePCA369.PauliPCA.XYaux
open Matrix QuantumOnePCA369.PauliPCA in
theorem solution :
    ∀ {n : ℕ} (x z : Bits n), pauli x z = tensorQ (fun j => if x j = 0 then (if z j = 0 then 1 else pauliZ) else (if z j = 0 then pauliX else pauliY)) := by
  intro n x z
  exact QuantumOnePCA369.PauliPCA.XYaux.pauli_eq_tensor x z
