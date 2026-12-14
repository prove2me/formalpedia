-- Prove2me | solution 1 for NoLowDegTest.fact_3_20
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T07:00:36.842417+00:00
-- url     : https://prove2.me/submissions/2dd524ff-f857-419a-946a-3b356fd62e8a

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_08.hex_c0.Def_NoLowDegTest_Degree2

set_option autoImplicit false

open Matrix ComplexOrder

open NoLowDegTest

namespace P2M_972769e4

lemma hyper_eq {m q : ℕ} [Fact q.Prime] (v : Fin m → ZMod q) (f : (Fin m → ZMod q) → ZMod q)
    (x : Fin m → ZMod q) :
    hyperState v f x =
      (if x ⬝ᵥ v = 0 then (1 : ℂ) else 0) * ((Real.sqrt q : ℝ) : ℂ) * phaseState f x := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hcard : (Fintype.card (Fin m → ZMod q) : ℝ) = (q : ℝ) ^ m := by simp [ZMod.card]
  have key : ((q : ℝ) ^ (-((m : ℝ) - 1) / 2) : ℝ) =
      Real.sqrt q * (Real.sqrt (Fintype.card (Fin m → ZMod q) : ℝ))⁻¹ := by
    rw [hcard, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq.le,
      ← Real.rpow_neg hq.le, ← Real.rpow_add hq]
    congr 1
    ring
  unfold hyperState phaseState
  split_ifs with h
  · rw [key]; push_cast; ring
  · simp

lemma proj_hyper {m q t : ℕ} [Fact q.Prime] (v : Fin m → ZMod q) (f : (Fin m → ZMod q) → ZMod q)
    (X Y : Fin t → (Fin m → ZMod q)) :
    proj (tensorPow (hyperState v f) t) X Y =
      (q : ℂ) ^ t * ((if ∀ j, X j ⬝ᵥ v = 0 then (1 : ℂ) else 0) *
        (if ∀ j, Y j ⬝ᵥ v = 0 then (1 : ℂ) else 0)) * proj (tensorPow (phaseState f) t) X Y := by
  have hprod : ∀ Z : Fin t → (Fin m → ZMod q), tensorPow (hyperState v f) t Z =
      (if ∀ j, Z j ⬝ᵥ v = 0 then (1 : ℂ) else 0) * ((Real.sqrt q : ℝ) : ℂ) ^ t *
        tensorPow (phaseState f) t Z := by
    intro Z
    simp only [tensorPow, hyper_eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_boole, Finset.mem_univ, true_implies]
  have hsq : ((Real.sqrt q : ℝ) : ℂ) ^ t * ((Real.sqrt q : ℝ) : ℂ) ^ t = (q : ℂ) ^ t := by
    rw [← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast; ring
  simp only [proj, Matrix.vecMulVec_apply, Pi.star_apply, hprod, star_mul', star_pow,
    Complex.star_def, Complex.conj_ofReal]
  rw [← hsq]
  split_ifs <;> simp; ring

end P2M_972769e4

open Classical in
open P2M_972769e4 in
theorem solution (m q t : ℕ) [Fact q.Prime] (hm : 1 ≤ m) :
    rho1 m q t =
        ((q : ℂ) ^ t * ((q : ℂ) ^ m - 1)⁻¹) •
          ∑ v ∈ Finset.univ.filter (fun v : Fin m → ZMod q => v ≠ 0),
            Pvt v t * rho0 m q t * Pvt v t ∧
      ∀ X Y : Fin t → (Fin m → ZMod q),
        rho1 m q t X Y =
          (q : ℂ) ^ t *
            (((q : ℂ) ^ m - 1)⁻¹ *
              ∑ v ∈ Finset.univ.filter (fun v : Fin m → ZMod q => v ≠ 0),
                (if ∀ j, X j ∈ hyperplane v then (1 : ℂ) else 0) *
                  (if ∀ j, Y j ∈ hyperplane v then (1 : ℂ) else 0)) *
            rho0 m q t X Y := by
  have hentry : ∀ X Y : Fin t → (Fin m → ZMod q),
      rho1 m q t X Y =
        (q : ℂ) ^ t *
          (((q : ℂ) ^ m - 1)⁻¹ *
            ∑ v ∈ Finset.univ.filter (fun v : Fin m → ZMod q => v ≠ 0),
              (if ∀ j, X j ⬝ᵥ v = 0 then (1 : ℂ) else 0) *
                (if ∀ j, Y j ⬝ᵥ v = 0 then (1 : ℂ) else 0)) *
          rho0 m q t X Y := by
    intro X Y
    set S : ℂ := ∑ Q : Matrix (Fin m) (Fin m) (ZMod q), ∑ ℓ : Fin m → ZMod q,
      proj (tensorPow (phaseState (quadPoly Q ℓ)) t) X Y with hS
    have h0 : rho0 m q t X Y = ((q : ℂ) ^ (m * m + m))⁻¹ * S := by
      unfold rho0
      rw [Matrix.smul_apply, smul_eq_mul]
      simp only [Matrix.sum_apply, hS]
    have h1 : rho1 m q t X Y = ((((q : ℂ) ^ m - 1) * (q : ℂ) ^ (m * m + m))⁻¹) *
        ∑ v ∈ Finset.univ.filter (fun v : Fin m → ZMod q => v ≠ 0),
          ((q : ℂ) ^ t * ((if ∀ j, X j ⬝ᵥ v = 0 then (1 : ℂ) else 0) *
            (if ∀ j, Y j ⬝ᵥ v = 0 then (1 : ℂ) else 0)) * S) := by
      unfold rho1
      rw [Matrix.smul_apply, smul_eq_mul]
      congr 1
      simp only [Matrix.sum_apply, proj_hyper, hS, Finset.mul_sum]
    rw [h1, h0, ← Finset.sum_mul, ← Finset.mul_sum, mul_inv]
    ring
  refine ⟨?_, ?_⟩
  · ext X Y
    rw [hentry, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
    simp only [Pvt, Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr (by ext v; simp) (fun v _ => by ring)
  · intro X Y
    rw [hentry]
    have hsum : (∑ v ∈ Finset.univ.filter (fun v : Fin m → ZMod q => v ≠ 0),
        (if ∀ j, X j ⬝ᵥ v = 0 then (1 : ℂ) else 0) * (if ∀ j, Y j ⬝ᵥ v = 0 then (1 : ℂ) else 0)) =
        ∑ v ∈ Finset.univ.filter (fun v : Fin m → ZMod q => v ≠ 0),
        (if ∀ j, X j ∈ hyperplane v then (1 : ℂ) else 0) *
          (if ∀ j, Y j ∈ hyperplane v then (1 : ℂ) else 0) := by
      refine Finset.sum_congr (by ext v; simp) (fun v _ => ?_)
      by_cases hX : ∀ j, X j ⬝ᵥ v = 0 <;> by_cases hY : ∀ j, Y j ⬝ᵥ v = 0 <;>
        simp [hyperplane, hX, hY]
    rw [hsum]
