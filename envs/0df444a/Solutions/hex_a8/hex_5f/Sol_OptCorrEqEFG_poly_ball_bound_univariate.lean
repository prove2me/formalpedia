-- Prove2me | solution 1 for OptCorrEqEFG.poly_ball_bound_univariate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:40:11.92147+00:00
-- url     : https://prove2.me/submissions/074f7848-a93a-4896-be21-e1cef5354c48

import Mathlib

open Polynomial in
theorem solution (τ : ℕ) (Q : Polynomial ℤ)
    (hQ : ∀ i, |Q.coeff i| < 2 ^ τ) (h : ∃ x : ℝ, Polynomial.aeval x Q = 0) :
    ∃ x : ℝ, Polynomial.aeval x Q = 0 ∧ |x| ≤ (2 : ℝ) ^ (τ + 1) := by
  by_cases hQ0 : Q = 0
  · exact ⟨0, by simp [hQ0], by simp⟩
  obtain ⟨x, hx⟩ := h
  refine ⟨x, hx, ?_⟩
  set p : ℝ[X] := Q.map (Int.castRingHom ℝ) with hp
  have hp0 : p ≠ 0 := by
    rw [hp]; exact (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 hQ0
  have hroot : p.IsRoot x := by
    have hA : algebraMap ℤ ℝ = Int.castRingHom ℝ := RingHom.ext_int _ _
    rw [IsRoot.def, hp, eval_map]; rw [aeval_def, hA] at hx; exact hx
  have h1 := hroot.norm_lt_cauchyBound hp0
  -- bound the Cauchy bound
  have hlead : (1 : ℝ) ≤ ‖p.leadingCoeff‖ := by
    have hl : p.leadingCoeff = (Q.leadingCoeff : ℝ) := by
      rw [hp, leadingCoeff_map_of_injective (RingHom.injective_int _)]; rfl
    rw [hl, Real.norm_eq_abs, ← Int.cast_abs]
    have : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hQ0
    exact_mod_cast Int.one_le_abs this
  have hcoef : ∀ i, ‖p.coeff i‖ ≤ (2 : ℝ) ^ τ := by
    intro i
    rw [hp, coeff_map, Real.norm_eq_abs]
    have := hQ i
    have : (|Q.coeff i| : ℝ) ≤ 2 ^ τ := by exact_mod_cast this.le
    simpa [Int.cast_abs] using this
  have hsup : (((Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) : NNReal) : ℝ) ≤ 2 ^ τ := by
    have : (Finset.range p.natDegree).sup (‖p.coeff ·‖₊) ≤ ((2 : NNReal) ^ τ) :=
      Finset.sup_le fun i _ => by
        exact NNReal.coe_le_coe.1 (by push_cast; exact hcoef i)
    exact_mod_cast this
  have hcb : (cauchyBound p : ℝ) ≤ 2 ^ τ + 1 := by
    simp only [cauchyBound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, coe_nnnorm]
    have hpos : (0 : ℝ) < ‖p.leadingCoeff‖ := by linarith
    have : (((Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) : NNReal) : ℝ) / ‖p.leadingCoeff‖ ≤ 2 ^ τ := by
      rw [div_le_iff₀ hpos]
      calc _ ≤ (2 : ℝ) ^ τ := hsup
        _ ≤ 2 ^ τ * ‖p.leadingCoeff‖ := le_mul_of_one_le_right (by positivity) hlead
    linarith
  have h2 : |x| < 2 ^ τ + 1 := by
    have : (‖x‖₊ : ℝ) < cauchyBound p := by exact_mod_cast h1
    rw [coe_nnnorm, Real.norm_eq_abs] at this
    linarith
  have h3 : (2 : ℝ) ^ τ + 1 ≤ 2 ^ (τ + 1) := by
    rw [pow_succ]; have : (1 : ℝ) ≤ 2 ^ τ := one_le_pow₀ (by norm_num); linarith
  linarith
