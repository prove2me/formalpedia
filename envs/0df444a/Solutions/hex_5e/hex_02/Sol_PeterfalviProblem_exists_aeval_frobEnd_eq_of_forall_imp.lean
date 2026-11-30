-- Prove2me | solution 1 for PeterfalviProblem.exists_aeval_frobEnd_eq_of_forall_imp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:45:46.607586+00:00
-- url     : https://prove2.me/submissions/c2004157-516a-4c94-a0c2-9bc7f5038f54

import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.AnnihilatingPolynomial
import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Theorems.hex_49.hex_f4.Thm_PeterfalviProblem_exists_frobenius_cyclic_vector

set_option autoImplicit false
open PeterfalviProblem
open Polynomial
variable (p q : ℕ) [Fact p.Prime]
namespace PeterfalviProblem
theorem _root_.solution (hq0 : q ≠ 0) {S S' : GaloisField p q}
    (hann : ∀ c : (ZMod p)[X],
      aeval (frobEnd p q) c S = 0 → aeval (frobEnd p q) c S' = 0) :
    ∃ a : (ZMod p)[X], aeval (frobEnd p q) a S = S' := by
  classical
  obtain ⟨θ, hθdvd, hθsurj⟩ := exists_frobenius_cyclic_vector p q hq0
  obtain ⟨cS, hcS⟩ := hθsurj S
  obtain ⟨cS', hcS'⟩ := hθsurj S'
  set m : (ZMod p)[X] := X ^ q - 1 with hm
  have hm0 : m ≠ 0 := by
    intro h0
    have hdm : ((X : (ZMod p)[X]) ^ q - 1).degree = (q : WithBot ℕ) := by
      rw [← C_1]
      exact degree_X_pow_sub_C (Nat.pos_of_ne_zero hq0) 1
    rw [← hm, h0, degree_zero] at hdm
    exact absurd hdm.symm (by simp)
  have haux : ∀ y : GaloisField p q, ∀ a b : (ZMod p)[X],
      aeval (frobEnd p q) (a * b) y
        = aeval (frobEnd p q) a (aeval (frobEnd p q) b y) := by
    intro y a b
    rw [map_mul, Module.End.mul_apply]
  set g : (ZMod p)[X] := GCDMonoid.gcd cS m with hg
  have hg0 : g ≠ 0 := gcd_ne_zero_of_right hm0
  set s₁ : (ZMod p)[X] := cS / g with hs₁def
  set m₁ : (ZMod p)[X] := m / g with hm₁def
  have hs₁ : g * s₁ = cS := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_left _ _)
  have hm₁ : g * m₁ = m := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_right _ _)
  have hm₁0 : m₁ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hm₁
    exact hm0 hm₁.symm
  -- `m₁` kills `S`, hence kills `S'`
  have hkillS : aeval (frobEnd p q) m₁ S = 0 := by
    rw [← hcS, ← haux θ m₁ cS]
    exact (hθdvd _).mpr ⟨s₁, by linear_combination (-(m₁)) * hs₁ + s₁ * hm₁⟩
  have hkillS' := hann m₁ hkillS
  -- hence `m ∣ m₁ * cS'`, and cancelling `m₁` gives `g ∣ cS'`
  rw [← hcS', ← haux θ m₁ cS'] at hkillS'
  obtain ⟨k, hk⟩ := (hθdvd _).mp hkillS'
  have hgcS' : cS' = g * k := by
    have hcancel : m₁ * cS' = m₁ * (g * k) := by
      linear_combination hk + (-(k)) * hm₁
    exact mul_left_cancel₀ hm₁0 hcancel
  -- Bézout: `s₁` and `m₁` are coprime
  have hcop : IsCoprime s₁ m₁ := by
    rw [hs₁def, hm₁def, hg]
    exact isCoprime_div_gcd_div_gcd hm0
  obtain ⟨u, v, huv⟩ := hcop
  -- the multiplier: `a := u * k`
  refine ⟨u * k, ?_⟩
  have hexpand : (u * k) * cS = cS' - v * k * m := by
    linear_combination (-(u * k)) * hs₁ + (-(v * k)) * hm₁ + (-1 : (ZMod p)[X]) * hgcS'
      + (g * k) * huv
  rw [← hcS, ← haux θ (u * k) cS, hexpand, map_sub, LinearMap.sub_apply, hcS',
    (hθdvd (v * k * m)).mpr ⟨v * k, by ring⟩, sub_zero]
end PeterfalviProblem
