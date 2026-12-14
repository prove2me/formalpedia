-- Prove2me | solution 1 for WellCondMPF.eq_5
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:28:58.344912+00:00
-- url     : https://prove2.me/submissions/46ce06ba-f851-4c04-8f8e-d44e48902ffa

import Mathlib
import Definitions.hex_18.hex_00.Def_WellCondMPF_Multiproduct

set_option autoImplicit false

/-!
# Eq. (5): the coefficients `a_j = Π_{q ≠ j} k_j² / (k_j² − k_q²)` solve system (4)

With the nodes `x_j = (k_j²)⁻¹`, the coefficient `a_j` is the value at `0` of the Lagrange basis
polynomial `L_j` of the nodes `x_1, …, x_m`.  Interpolating the monomial `X ^ l` (`l < m`) at
these nodes and evaluating at `0` gives `Σ_j a_j x_j ^ l = 0 ^ l`, which is system (4).
-/

open WellCondMPF

namespace WellCondMPFEq5

open Polynomial

/-- Squares of distinct positive reals are distinct. -/
private lemma sq_sub_sq_ne_zero {m : ℕ} (k : Fin m → ℝ) (hpos : ∀ j, 0 < k j)
    (hinj : Function.Injective k) {j q : Fin m} (hqj : q ≠ j) : k j ^ 2 - k q ^ 2 ≠ 0 := by
  intro h
  have h1 : k j ^ 2 = k q ^ 2 := sub_eq_zero.mp h
  have h2 : k j = k q := (sq_eq_sq₀ (hpos j).le (hpos q).le).mp h1
  exact hqj (hinj h2).symm

/-- The nodes `(k j ^ 2)⁻¹` are pairwise distinct. -/
private lemma node_injective {m : ℕ} (k : Fin m → ℝ) (hpos : ∀ j, 0 < k j)
    (hinj : Function.Injective k) : Function.Injective (fun j : Fin m => (k j ^ 2)⁻¹) := by
  intro i j hij
  have h1 : k i ^ 2 = k j ^ 2 := inv_injective hij
  exact hinj ((sq_eq_sq₀ (hpos i).le (hpos j).le).mp h1)

/-- The linear polynomial that is `1` at `a⁻¹` and `0` at `b⁻¹` takes the value `a / (a - b)`
at `0`. -/
private lemma eval_zero_basisDivisor_inv {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a - b ≠ 0) :
    (Lagrange.basisDivisor a⁻¹ b⁻¹).eval 0 = a / (a - b) := by
  have hba : b - a ≠ 0 := by
    intro h
    apply hab
    linarith
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, inv_sub_inv ha hb]
  field_simp
  ring

/-- The coefficient of Eq. (5) is the value at `0` of the Lagrange basis polynomial for the
nodes `(k j ^ 2)⁻¹`. -/
private lemma eq5Coef_eq_eval_basis {m : ℕ} (k : Fin m → ℝ) (hpos : ∀ j, 0 < k j)
    (hinj : Function.Injective k) (j : Fin m) :
    eq5Coef k j = (Lagrange.basis Finset.univ (fun i : Fin m => (k i ^ 2)⁻¹) j).eval 0 := by
  rw [eq5Coef, Lagrange.basis, eval_prod]
  refine Finset.prod_congr rfl fun q hq => ?_
  have hqj : q ≠ j := (Finset.mem_erase.mp hq).1
  exact (eval_zero_basisDivisor_inv (pow_ne_zero 2 (hpos j).ne') (pow_ne_zero 2 (hpos q).ne')
    (sq_sub_sq_ne_zero k hpos hinj hqj)).symm

/-- System (4) for the coefficients of Eq. (5): Lagrange interpolation of `X ^ l` at the nodes
`(k j ^ 2)⁻¹`, evaluated at `0`. -/
private lemma solvesSystem4_eq5Coef {m : ℕ} (k : Fin m → ℝ) (hpos : ∀ j, 0 < k j)
    (hinj : Function.Injective k) : SolvesSystem4 m k (eq5Coef k) := by
  intro l hl
  have hvs : Set.InjOn (fun i : Fin m => (k i ^ 2)⁻¹) (Finset.univ : Finset (Fin m)) :=
    (node_injective k hpos hinj).injOn
  have hdeg : ((X : ℝ[X]) ^ l).degree < ((Finset.univ : Finset (Fin m)).card : WithBot ℕ) := by
    rw [degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hl
  have heval := congrArg (eval (0 : ℝ)) (Lagrange.eq_interpolate hvs hdeg)
  rw [Lagrange.interpolate_apply, eval_finsetSum, eval_pow, eval_X] at heval
  rw [← zero_pow_eq, heval]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, ← eq5Coef_eq_eval_basis k hpos hinj j, pow_mul,
    inv_pow, mul_comm]

/-- The second form of the coefficient: `k_j² / (k_j² − k_q²) = 1 / (1 − (k_q / k_j)²)`. -/
private lemma eq5Coef_eq_prod_one_div {m : ℕ} (k : Fin m → ℝ) (hpos : ∀ j, 0 < k j)
    (j : Fin m) :
    eq5Coef k j = ∏ q ∈ Finset.univ.erase j, 1 / (1 - (k q / k j) ^ 2) := by
  rw [eq5Coef]
  refine Finset.prod_congr rfl fun q _ => ?_
  have hj : k j ≠ 0 := (hpos j).ne'
  have h1 : 1 - (k q / k j) ^ 2 = (k j ^ 2 - k q ^ 2) / k j ^ 2 := by
    field_simp
  rw [h1, one_div_div]

end WellCondMPFEq5

theorem solution (m : ℕ) (k : Fin m → ℝ) (hpos : ∀ j, 0 < k j) (hinj : Function.Injective k) :
    SolvesSystem4 m k (eq5Coef k) ∧
      ∀ j : Fin m, eq5Coef k j = ∏ q ∈ Finset.univ.erase j, 1 / (1 - (k q / k j) ^ 2) :=
  ⟨WellCondMPFEq5.solvesSystem4_eq5Coef k hpos hinj,
    fun j => WellCondMPFEq5.eq5Coef_eq_prod_one_div k hpos j⟩
