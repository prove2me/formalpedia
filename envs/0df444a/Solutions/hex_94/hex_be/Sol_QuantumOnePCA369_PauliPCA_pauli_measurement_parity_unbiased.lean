-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.pauli_measurement_parity_unbiased
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:05:48.012118+00:00
-- url     : https://prove2.me/submissions/8ccca68e-3d1c-425b-993b-2105bc2891d1

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Theorems.hex_68.hex_9c.Thm_QuantumOnePCA369_PauliPCA_pauli_eq_tensor_XYZ
open Matrix
namespace QuantumOnePCA369.PauliPCA.PZaux
open QuantumOnePCA369.PauliPCA
theorem sgn_add' (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;>
    simp [sgn, h11, show (1 : ZMod 2).val = 1 from rfl, show (0 : ZMod 2).val = 0 from rfl]
theorem prod_sgn {ι : Type*} (S : Finset ι) (c : ι → ZMod 2) :
    ∏ j ∈ S, sgn (c j) = sgn (∑ j ∈ S, c j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sgn, show (0 : ZMod 2).val = 0 from rfl]
  | insert j S hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, sgn_add']
lemma sum_zmod2 {β : Type*} [AddCommMonoid β] (f : ZMod 2 → β) : ∑ x : ZMod 2, f x = f 0 + f 1 :=
  Fin.sum_univ_two f
lemma h2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
lemma h20 : (2 : ZMod 2) = 0 := by decide
lemma s0 : sgn 0 = 1 := by simp [sgn]
lemma s1 : sgn 1 = -1 := by simp [sgn, show (1 : ZMod 2).val = 1 from rfl]
def basisOf (a b : ZMod 2) : PauliBasis :=
  if a = 0 then PauliBasis.Z else if b = 0 then PauliBasis.X else PauliBasis.Y
def tau (a b : ZMod 2) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  if a = 0 then (if b = 0 then 1 else pauliZ) else (if b = 0 then pauliX else pauliY)
def wt (a b c : ZMod 2) : ℂ := if a = 0 ∧ b = 0 then 1 else sgn c
lemma site (a b : ZMod 2) (u v : ZMod 2) :
    tau a b u v = ∑ c : ZMod 2, wt a b c * (basisOf a b).proj c u v := by
  rw [sum_zmod2]
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;>
  rcases h2 u with rfl | rfl <;> rcases h2 v with rfl | rfl <;>
  simp [tau, wt, basisOf, PauliBasis.proj, PauliBasis.obs, pauliX, pauliY, pauliZ, s0, s1,
    Matrix.one_apply] <;> (try split_ifs) <;>
    first | ring | (exact absurd (by decide) ‹_›) | norm_num
lemma prod_wt {n : ℕ} (x z y : Bits n) :
    ∏ j, wt (x j) (z j) (y j) = sgn (∑ j ∈ Finset.univ.filter (fun j => x j ≠ 0 ∨ z j ≠ 0), y j) := by
  rw [← prod_sgn, Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold wt
  by_cases h : x j = 0 ∧ z j = 0
  · rw [if_pos h, if_neg (by tauto)]
  · rw [if_neg h, if_pos (by tauto)]
theorem parity_unbiased {n : ℕ} (x z : Bits n) (ρ : Matrix (Bits n) (Bits n) ℂ) :
    ∑ y : Bits n, (sgn (∑ j ∈ Finset.univ.filter (fun j => x j ≠ 0 ∨ z j ≠ 0), y j)).re *
        bornProb ρ (fun j => basisOf (x j) (z j)) y =
      (Matrix.trace (ρ * pauli x z)).re := by
  have hexp : pauli x z = ∑ y : Bits n,
      sgn (∑ j ∈ Finset.univ.filter (fun j => x j ≠ 0 ∨ z j ≠ 0), y j) •
        tensorQ (fun j => (basisOf (x j) (z j)).proj (y j)) := by
    rw [pauli_eq_tensor_XYZ]
    ext a b
    simp only [tensorQ, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hj : ∀ j, (if x j = 0 then (if z j = 0 then 1 else pauliZ) else
        (if z j = 0 then pauliX else pauliY) : Matrix (ZMod 2) (ZMod 2) ℂ) (a j) (b j) =
        ∑ c : ZMod 2, wt (x j) (z j) c * (basisOf (x j) (z j)).proj c (a j) (b j) := fun j =>
      site (x j) (z j) (a j) (b j)
    simp_rw [hj]
    rw [Finset.prod_univ_sum, ← Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.prod_mul_distrib, prod_wt]
  rw [hexp, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  set s := ∑ j ∈ Finset.univ.filter (fun j => x j ≠ 0 ∨ z j ≠ 0), y j
  have hr : sgn s = ((sgn s).re : ℂ) := by
    unfold sgn
    rcases neg_one_pow_eq_or ℂ s.val with h | h <;> rw [h] <;> simp
  rw [Matrix.mul_smul, Matrix.trace_smul, hr, smul_eq_mul, Complex.re_ofReal_mul]
  rfl
end QuantumOnePCA369.PauliPCA.PZaux
open Matrix QuantumOnePCA369.PauliPCA in
theorem solution :
    ∀ {n : ℕ} (x z : Bits n) (ρ : Matrix (Bits n) (Bits n) ℂ), ∑ y : Bits n, (sgn (∑ j ∈ Finset.univ.filter (fun j => x j ≠ 0 ∨ z j ≠ 0), y j)).re * bornProb ρ (fun j => if x j = 0 then PauliBasis.Z else if z j = 0 then PauliBasis.X else PauliBasis.Y) y = (Matrix.trace (ρ * pauli x z)).re := by
  intro n x z ρ
  exact QuantumOnePCA369.PauliPCA.PZaux.parity_unbiased x z ρ
