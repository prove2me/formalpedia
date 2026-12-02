-- Prove2me | solution 1 for HKOT23.GKKT.scaled_envelope_moment
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:19:34.378171+00:00
-- url     : https://prove2.me/submissions/f45ba226-fc7d-4637-82c6-37196e7fbf1a

import Mathlib
set_option autoImplicit false
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open MeasureTheory Set

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R Z : Ω → ℝ) (hR : ∀ x, 0 ≤ R x) (hZ : ∀ x, 0 ≤ Z x)
    (hRm : Measurable R) (hIntExp : Integrable (fun x => Real.exp (Z x/512)) μ)
    (n p : ℕ) (hn : 0 < n) (hp : p ≤ n)
    (α : ℝ) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (henvelope : ∀ x, min ((R x)^2) (R x) ≤ α*(1+Z x/(1280*(n : ℝ))))
    (hexp : (∫ x, Real.exp (Z x/512) ∂μ) ≤ 2) :
    (∫ x, (R x)^(2*p) ∂μ) ≤ 2*α^p := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp' : (p : ℝ) ≤ n := by exact_mod_cast hp
  have hs : α ≤ Real.sqrt α := by
    have hsq := Real.sq_sqrt hα
    have hs0 := Real.sqrt_nonneg α
    nlinarith
  have hpoint (x : Ω) : (R x)^(2*p) ≤ α^p * Real.exp (Z x/512) := by
    let b := 1+Z x/(1280*(n : ℝ))
    have hb : 1 ≤ b := by
      have he := div_nonneg (hZ x) (by positivity : (0:ℝ) ≤ 1280*n)
      dsimp [b]
      linarith
    have hbound : R x ≤ Real.sqrt α*b := by
      have he := henvelope x
      change min ((R x)^2) (R x) ≤ α*b at he
      by_cases hr : (R x)^2 ≤ R x
      · rw [min_eq_left hr] at he
        have hab : α*b ≤ α*b^2 :=
          mul_le_mul_of_nonneg_left (by nlinarith : b ≤ b^2) hα
        have heq : (Real.sqrt α*b)^2=α*b^2 := by rw [mul_pow,Real.sq_sqrt hα]
        nlinarith [hR x, mul_nonneg (Real.sqrt_nonneg α) (by linarith : 0 ≤ b)]
      · rw [min_eq_right (le_of_not_ge hr)] at he
        exact he.trans (mul_le_mul_of_nonneg_right hs (by linarith))
    have hpoly : b^(2*p) ≤ Real.exp (Z x/512) := by
      have hbexp : b ≤ Real.exp (Z x/(1280*(n : ℝ))) := by
        simpa [b,add_comm] using Real.add_one_le_exp (Z x/(1280*(n : ℝ)))
      calc
        _ ≤ (Real.exp (Z x/(1280*(n : ℝ))))^(2*p) :=
          pow_le_pow_left₀ (by linarith) hbexp _
        _ = Real.exp ((2*p : ℕ)*(Z x/(1280*(n : ℝ)))) := (Real.exp_nat_mul _ _).symm
        _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          push_cast
          rw [le_div_iff₀ (by norm_num : (0:ℝ)<512)]
          have hnq : Z x/(1280*(n : ℝ))*(1280*(n : ℝ))=Z x :=
            div_mul_cancel₀ _ (by positivity)
          nlinarith [mul_le_mul_of_nonneg_right hp'
            (div_nonneg (hZ x) (by positivity : (0:ℝ) ≤ 1280*n))]
    calc
      _ ≤ (Real.sqrt α*b)^(2*p) := pow_le_pow_left₀ (hR x) hbound _
      _ = α^p*b^(2*p) := by rw [mul_pow,pow_mul,Real.sq_sqrt hα]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpoly (pow_nonneg hα _)
  have hleft : Integrable (fun x => (R x)^(2*p)) μ := by
    apply Integrable.mono' (hIntExp.const_mul (α^p)) (hRm.pow_const (2*p)).aestronglyMeasurable
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hR x) _)]
    exact hpoint x
  calc
    _ ≤ ∫ x, α^p*Real.exp (Z x/512) ∂μ :=
      integral_mono hleft (hIntExp.const_mul _) hpoint
    _ = α^p*(∫ x, Real.exp (Z x/512) ∂μ) := integral_const_mul _ _
    _ ≤ α^p*2 := mul_le_mul_of_nonneg_left hexp (pow_nonneg hα _)
    _ = _ := mul_comm _ _
