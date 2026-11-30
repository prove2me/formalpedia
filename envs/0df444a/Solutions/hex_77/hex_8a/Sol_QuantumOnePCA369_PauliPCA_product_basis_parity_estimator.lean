-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.product_basis_parity_estimator
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:48:46.793659+00:00
-- url     : https://prove2.me/submissions/4425468d-f6f7-4f37-8ab8-15be468162c2

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
open Matrix
namespace QuantumOnePCA369.PauliPCA.BQaux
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
lemma proj_diff (b : PauliBasis) : b.proj 0 - b.proj 1 = b.obs := by
  have s0 : sgn 0 = 1 := by simp [sgn]
  have s1 : sgn 1 = -1 := by simp [sgn, show (1 : ZMod 2).val = 1 from rfl]
  simp only [PauliBasis.proj, s0, s1, one_smul, neg_smul, ← smul_sub]
  rw [show (1 + b.obs) - (1 + -b.obs) = (2 : ℂ) • b.obs by
    rw [two_smul]; abel, smul_smul]
  norm_num
theorem obs_expand {n : ℕ} (θ : PauliSetting n) :
    tensorQ (fun j => (θ j).obs) =
      ∑ y : Bits n, sgn (∑ j, y j) • tensorQ (fun j => (θ j).proj (y j)) := by
  ext a b
  simp only [tensorQ, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hj : ∀ j, (θ j).obs (a j) (b j) = ∑ c : ZMod 2, sgn c * (θ j).proj c (a j) (b j) := by
    intro j
    rw [← proj_diff, sum_zmod2]
    simp [sgn, show (1 : ZMod 2).val = 1 from rfl, sub_eq_add_neg]
  simp_rw [hj]
  rw [Finset.prod_univ_sum]
  rw [← Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib, prod_sgn]
theorem parity_estimator {n : ℕ} (θ : PauliSetting n) (ρ : Matrix (Bits n) (Bits n) ℂ) :
    ∑ y : Bits n, (sgn (∑ j, y j)).re * bornProb ρ θ y =
      (Matrix.trace (ρ * tensorQ (fun j => (θ j).obs))).re := by
  rw [obs_expand, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hr : sgn (∑ j, y j) = ((sgn (∑ j, y j)).re : ℂ) := by
    unfold sgn
    rcases neg_one_pow_eq_or ℂ (∑ j, y j).val with h | h <;> rw [h] <;> simp
  rw [Matrix.mul_smul, Matrix.trace_smul, hr, smul_eq_mul, Complex.re_ofReal_mul]
  rfl
end QuantumOnePCA369.PauliPCA.BQaux
open Matrix QuantumOnePCA369.PauliPCA in
theorem solution :
    ∀ {n : ℕ} (θ : PauliSetting n) (ρ : Matrix (Bits n) (Bits n) ℂ), tensorQ (fun j => (θ j).obs) = ∑ y : Bits n, sgn (∑ j, y j) • tensorQ (fun j => (θ j).proj (y j)) ∧ ∑ y : Bits n, (sgn (∑ j, y j)).re * bornProb ρ θ y = (Matrix.trace (ρ * tensorQ (fun j => (θ j).obs))).re := by
  intro n θ ρ
  exact ⟨QuantumOnePCA369.PauliPCA.BQaux.obs_expand θ, QuantumOnePCA369.PauliPCA.BQaux.parity_estimator θ ρ⟩
