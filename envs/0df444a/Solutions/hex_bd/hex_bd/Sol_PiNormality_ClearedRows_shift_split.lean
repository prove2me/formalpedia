-- Prove2me | solution 1 for PiNormality.ClearedRows.shift_split
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T09:45:45.193523+00:00
-- url     : https://prove2.me/submissions/c19bbd9f-5321-45b4-af9a-65807f78d5ee

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Theorems.hex_b5.hex_12.Thm_OAI_PiExponent_RowTranslation_shiftCoefficient_eq
namespace OAI

namespace PiExponent.RowTranslation

open scoped BigOperators
open MvPolynomial

section PolynomialShift
variable {σ R : Type*} [CommSemiring R]







theorem shift_add (c d : σ → R) (p : MvPolynomial σ R) :
    shift c (shift d p) = shift (fun i => c i + d i) p := by
  have h : (shift c).comp (shift d) = shift (fun i => c i + d i) := by
    ext r i <;> simp [add_assoc]
  exact DFunLike.congr_fun h p





theorem coeff_shift (c : σ → R) (p : MvPolynomial σ R) (β : σ →₀ ℕ) :
    (shift c p).coeff β =
      ∑ a ∈ p.support, p.coeff a * shiftCoefficient c β a := by
  classical
  conv_lhs => rw [p.as_sum]
  simp only [map_sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [show monomial a (p.coeff a) = C (p.coeff a) * monomial a 1 by simp [C_mul_monomial]]
  simp [shiftCoefficient, coeff_C_mul]

theorem coeff_shift_over (c : σ → R) (p : MvPolynomial σ R) (β : σ →₀ ℕ)
    (S : Finset (σ →₀ ℕ)) (hp : p.support ⊆ S) :
    (shift c p).coeff β = ∑ a ∈ S, p.coeff a * shiftCoefficient c β a := by
  classical
  rw [coeff_shift]
  apply Finset.sum_subset hp
  intro a ha hnot
  simp [MvPolynomial.notMem_support_iff.mp hnot]



end PolynomialShift

section FiniteExpansion
variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]















end FiniteExpansion

section FormalSeriesRow
variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]













end FormalSeriesRow

section FiniteExpansion
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
















end FiniteExpansion

variable {R : Type*} [CommRing R]













end PiExponent.RowTranslation

end OAI

open scoped BigOperators
open OAI.PiExponent

namespace PiNormality.ClearedRows

open InterpolationMatrix



/-- A common label set for the shifted monomials of every selected column. -/
theorem support_shift_subset {m : ℕ} (z : Fin m → ℂ) (α : Fin m → ℕ)
    (S : Finset (Fin m →₀ ℕ))
    (hS : ∀ a : Fin m →₀ ℕ, (∀ i, a i ≤ α i) → a ∈ S) :
    (RowTranslation.shift (fun i => Polynomial.C (z i))
      (MvPolynomial.monomial (exponentVector α) (1 : Polynomial ℂ))).support ⊆ S := by
  classical
  intro a ha
  apply hS
  intro i
  by_contra! h
  apply MvPolynomial.mem_support_iff.mp ha
  change RowTranslation.shiftCoefficient _ a (exponentVector α) = _
  rw [RowTranslation.shiftCoefficient_eq]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [Nat.choose_eq_zero_of_lt h]









































open MatrixArithmetic



end PiNormality.ClearedRows
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open PiNormality PiNormality.ClearedRows
open PiNormality.ClearedRows
theorem solution {m : ℕ} (z : Fin m → ℂ) (q : Fin m → ℂ)
    (G : Fin m → Polynomial ℂ) (β α : Fin m → ℕ)
    (S : Finset (Fin m →₀ ℕ))
    (hS : ∀ a : Fin m →₀ ℕ, (∀ i, a i ≤ α i) → a ∈ S) :
    RowTranslation.shiftCoefficient
      (fun i => Polynomial.C (z i) + Polynomial.C (q i) * G i)
      (exponentVector β) (exponentVector α) =
    ∑ a ∈ S, Polynomial.C (centerFactor z a α *
          (∏ i, ((a i).choose (β i) : ℂ)) * ∏ i, q i ^ (a i - β i)) *
        ∏ i, G i ^ (a i - β i) := by
  classical
  let p := RowTranslation.shift (fun i => Polynomial.C (z i))
    (MvPolynomial.monomial (exponentVector α) (1 : Polynomial ℂ))
  have hcc (a : Fin m →₀ ℕ) : p.coeff a = Polynomial.C (centerFactor z a α) := by
    change RowTranslation.shiftCoefficient _ a (exponentVector α) = _
    rw [RowTranslation.shiftCoefficient_eq]
    simp [centerFactor]
  have hsplit : RowTranslation.shiftCoefficient
        (fun i => Polynomial.C (z i) + Polynomial.C (q i) * G i)
        (exponentVector β) (exponentVector α) =
      (RowTranslation.shift (fun i => Polynomial.C (q i) * G i) p).coeff
        (exponentVector β) := by
    simp only [p, RowTranslation.shift_add, RowTranslation.shiftCoefficient, add_comm]
  rw [hsplit, RowTranslation.coeff_shift_over _ _ _ S (support_shift_subset z α S hS)]
  apply Finset.sum_congr rfl
  intro a _
  rw [hcc, RowTranslation.shiftCoefficient_eq]
  simp only [exponentVector_apply, mul_pow, Finset.prod_mul_distrib, map_mul, map_prod,
    map_pow, map_natCast]
  ring
