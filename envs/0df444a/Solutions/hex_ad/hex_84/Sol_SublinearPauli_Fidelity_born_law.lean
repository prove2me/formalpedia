-- Prove2me | solution 1 for SublinearPauli.Fidelity.born_law
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:10:49.423336+00:00
-- url     : https://prove2.me/submissions/53a63bff-6cfd-4113-b6d6-8e1214604c7f

import Mathlib
import Definitions.hex_d6.hex_fd.Def_SublinearPauli_Fidelity_Protocol
import Theorems.hex_1a.hex_dd.Thm_SublinearPauli_Fidelity_born_expansion

open scoped ComplexOrder

namespace PALaw
open SublinearPauli.Fidelity

noncomputable def cc : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

lemma cc_mul : cc * cc = 1 / 2 := by
  unfold cc
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast; ring

lemma cc_sq : cc ^ 2 = 1 / 2 := by rw [sq, cc_mul]

lemma cc_conj : (starRingEnd ℂ) cc = cc := by unfold cc; exact Complex.conj_ofReal _

noncomputable def uvec (A : Axis) (s : ℤˣ) : Fin 2 → ℂ :=
  match A with
  | .Z => if s = 1 then ![1, 0] else ![0, 1]
  | .X => fun i => cc * ![1, (((s : ℤ) : ℂ))] i
  | .Y => fun i => cc * ![1, Complex.I * (((s : ℤ) : ℂ))] i

lemma single (A : Axis) (s : ℤˣ) (a b : Fin 2) :
    ((if b = a then (1 : ℂ) else 0) + (((s : ℤ) : ℂ)) * SublinearPauli.Fidelity.pauli1 A.toLetter b a) / 2
      = uvec A s b * (starRingEnd ℂ) (uvec A s a) := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> cases A <;> fin_cases a <;> fin_cases b <;>
    simp [uvec, SublinearPauli.Fidelity.pauli1, DirectFidelity.State.pauli1, Letter.index,
      Axis.toLetter, cc_conj]
  all_goals (ring_nf; try simp only [cc_sq, Complex.I_sq]; try ring_nf)


noncomputable def vv {N : ℕ} (B : PauliBasis N) (x : PSDPolyApprox.Cube N) (a : ClassicalShadow.Linear.Bits N) : ℂ :=
  ∏ j, uvec (B j) (x j) (a j)

lemma povm_outer {N : ℕ} (B : PauliBasis N) (x : PSDPolyApprox.Cube N) (b a : ClassicalShadow.Linear.Bits N) :
    povm B x b a = vv B x b * (starRingEnd ℂ) (vv B x a) := by
  simp only [povm, Matrix.of_apply, vv, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => single _ _ _ _

lemma born_nonneg {N : ℕ} (σ : ClassicalShadow.Linear.Op N) (hσ : σ.PosSemidef) (B : PauliBasis N)
    (x : PSDPolyApprox.Cube N) : 0 ≤ bornProb σ B x := by
  have h := hσ.dotProduct_mulVec_nonneg (vv B x)
  have heq : (σ * povm B x).trace = star (vv B x) ⬝ᵥ Matrix.mulVec σ (vv B x) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec, povm_outer,
      Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [RCLike.star_def]
    ring
  unfold bornProb
  rw [heq]
  exact (Complex.le_def.1 h).1

lemma sum_units (f : ℤˣ → ℝ) : ∑ u : ℤˣ, f u = f 1 + f (-1) := by
  have : (Finset.univ : Finset ℤˣ) = {1, -1} := by
    ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact Int.units_eq_one_or u
  rw [this, Finset.sum_pair (by decide)]

lemma sum_chi {N : ℕ} (S : Finset (Fin N)) :
    ∑ x : PSDPolyApprox.Cube N, PSDPolyApprox.chi S x = if S = ∅ then (2 : ℝ) ^ N else 0 := by
  have h1 : ∀ x : PSDPolyApprox.Cube N, PSDPolyApprox.chi S x =
      ∏ j, (if j ∈ S then (((x j : ℤ) : ℝ)) else 1) := by
    intro x; unfold PSDPolyApprox.chi
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun j (u : ℤˣ) => if j ∈ S then (((u : ℤ) : ℝ)) else 1)]
  simp_rw [sum_units]
  have h2 : ∀ j : Fin N, ((if j ∈ S then (((1 : ℤˣ) : ℤ) : ℝ) else 1) +
      if j ∈ S then ((((-1 : ℤˣ)) : ℤ) : ℝ) else 1) = if j ∈ S then 0 else 2 := by
    intro j; split_ifs <;> norm_num
  simp_rw [h2]
  by_cases hS : S = ∅
  · subst hS; simp
  · rw [if_neg hS]
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 hS
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

end PALaw

open ClassicalShadow.Linear SublinearPauli.Fidelity

theorem solution {N : ℕ} (σ : Op N) (hσ : WildeQIT.IsDensityOperator σ) (B : PauliBasis N) :
    (∀ x : PSDPolyApprox.Cube N, 0 ≤ bornProb σ B x) ∧
      ∑ x : PSDPolyApprox.Cube N, bornProb σ B x = 1 := by
  refine ⟨fun x => PALaw.born_nonneg σ hσ.1 B x, ?_⟩
  simp_rw [born_expansion σ B]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, PALaw.sum_chi, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (∅ : Finset (Fin N)), if_pos (Finset.mem_univ _)]
  have hI : restrict B ∅ = fun _ => Letter.I := by funext j; simp [restrict]
  have hW : DirectFidelity.State.W (fun j => (restrict B ∅ j).index) = 1 := by
    rw [hI]; ext a b
    simp only [DirectFidelity.State.W, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; rw [if_pos rfl]
      refine Finset.prod_eq_one fun i _ => ?_
      generalize a i = u
      fin_cases u <;> simp [Letter.index, DirectFidelity.State.pauli1]
    · rw [if_neg hab]
      obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
        by_contra hc; push Not at hc; exact hab (funext hc)
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      revert hi; generalize a i = u; generalize b i = v
      fin_cases u <;> fin_cases v <;> simp [Letter.index, DirectFidelity.State.pauli1]
  unfold coeff DirectFidelity.State.chi DirectFidelity.State.dim
  rw [hW, Matrix.mul_one, hσ.2, Complex.one_re]
  have hd : Real.sqrt ((2 : ℝ) ^ N) * Real.sqrt ((2 : ℝ) ^ N) = 2 ^ N :=
    Real.mul_self_sqrt (by positivity)
  have hpos : 0 < Real.sqrt ((2 : ℝ) ^ N) := Real.sqrt_pos.2 (by positivity)
  field_simp
  rw [Real.sq_sqrt (by positivity)]
