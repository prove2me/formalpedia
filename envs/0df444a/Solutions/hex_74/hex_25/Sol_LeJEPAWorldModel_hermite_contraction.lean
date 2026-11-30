-- Prove2me | solution 1 for LeJEPAWorldModel.hermite_contraction
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T17:34:32.627872+00:00
-- url     : https://prove2.me/submissions/6e36799a-49d1-42c0-a708-39d9193bda21

import Mathlib
import Definitions.hex_4d.hex_3c.Def_LeJEPAWorldModel_Basic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace LeJEPAWorldModel

theorem _root_.solution (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (k : ℕ) (z : ℝ) :
    ∫ η, hermiteHe k (ρ * z + Real.sqrt (1 - ρ ^ 2) * η) ∂gaussianReal 0 1 = ρ ^ k * hermiteHe k z := by
  have hd (n : ℕ) : (Polynomial.hermite (n+1)).derivative =
      Polynomial.C (n+1 : ℤ) * Polynomial.hermite n := by
    induction n with
    | zero => simp [Polynomial.hermite_one]
    | succ n ih =>
      rw [Polynomial.hermite_succ (n+1), Polynomial.derivative_sub,
        Polynomial.derivative_mul, Polynomial.derivative_X, ih,
        Polynomial.derivative_mul, Polynomial.derivative_C]
      rw [Polynomial.hermite_succ n]
      push_cast
      simp only [map_add, map_one]
      ring
  let μ := gaussianReal 0 1
  let s := Real.sqrt (1 - ρ ^ 2)
  let y := fun x : ℝ => ρ * z + s*x
  have hs : s^2 = 1-ρ^2 := Real.sq_sqrt (by nlinarith [mul_pos hρ0 (sub_pos.mpr hρ1)])
  have polyInt (P : Polynomial ℝ) : Integrable (fun x => P.eval x) μ := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => simpa only [Polynomial.eval_add, Pi.add_def] using hP.add hQ
    | monomial n a =>
      have hp := integrable_pow_of_mem_interior_integrableExpSet
        (X := fun x : ℝ => x) (μ := gaussianReal 0 1) (by simp) n
      simpa [Polynomial.eval_monomial] using hp.const_mul a
  have weighted (f : ℝ → ℝ) (hf : Integrable f μ) :
      Integrable (fun x => gaussianPDFReal 0 1 x * f x) := by
    rw [show μ = volume.withDensity (gaussianPDF 0 1) from
      gaussianReal_of_var_ne_zero _ one_ne_zero] at hf
    simpa [Pi.smul_apply, smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)).mp hf
  have pdfD (x : ℝ) : HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
    have dq : HasDerivAt (fun t : ℝ => -t^2/2) (-x) x := by
      exact (((hasDerivAt_id x).pow 2).neg.div_const 2).congr_deriv (by simp [id]; ring)
    have de := dq.exp.const_mul (Real.sqrt (2*Real.pi))⁻¹
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    exact de.congr_deriv (by ring)
  have stein (f f' : ℝ → ℝ) (d : ∀ x, HasDerivAt f (f' x) x)
      (hf : Integrable f μ) (hf' : Integrable f' μ)
      (hxf : Integrable (fun x => x * f x) μ) :
      ∫ x, x * f x ∂μ = ∫ x, f' x ∂μ := by
    have w := (weighted _ hxf).neg
    have ibp := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := gaussianPDFReal 0 1) (v := f) (u' := fun x => -x * gaussianPDFReal 0 1 x)
      (v' := f') (fun x _ => pdfD x) (fun x _ => d x)
      (weighted _ hf') (by convert w using 1; ext x; simp; ring) (weighted _ hf)
    dsimp only [μ]
    rw [integral_gaussianReal_eq_integral_smul (f := fun x => x * f x) one_ne_zero,
      integral_gaussianReal_eq_integral_smul (f := f') one_ne_zero]
    simp only [smul_eq_mul]
    rw [ibp]
    simp only [neg_mul, ← integral_neg, neg_neg]
    apply integral_congr_ae
    filter_upwards with x
    ring
  have hInt (n : ℕ) : Integrable (fun x => hermiteHe n (y x)) μ := by
    convert polyInt (((Polynomial.hermite n).map (algebraMap ℤ ℝ)).comp
        (Polynomial.C (ρ*z) + Polynomial.C s * Polynomial.X)) using 1
    congr 1
    funext x
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_map_algebraMap]
    rfl
  have hxInt (n : ℕ) : Integrable (fun x => x * hermiteHe n (y x)) μ := by
    convert polyInt (Polynomial.X * (((Polynomial.hermite n).map (algebraMap ℤ ℝ)).comp
        (Polynomial.C (ρ*z) + Polynomial.C s * Polynomial.X))) using 1
    congr 1
    funext x
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_map_algebraMap]
    rfl
  have recH (n : ℕ) (x : ℝ) : hermiteHe (n+2) x =
      x * hermiteHe (n+1) x - (n+1 : ℝ) * hermiteHe n x := by
    unfold hermiteHe
    rw [Polynomial.hermite_succ (n+1), hd]
    simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, map_add, map_natCast, map_one]
  change (∫ x, hermiteHe k (y x) ∂μ) = _
  induction k using Nat.twoStepInduction with
  | zero => simp [μ, hermiteHe]
  | one =>
    have hi : Integrable (fun x : ℝ => x) μ :=
      (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
    simp only [hermiteHe, Polynomial.hermite_one, Polynomial.aeval_X, pow_one, y]
    rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul]
    simp [μ]
    rw [integral_const_mul s (fun a : ℝ => a), integral_id_gaussianReal, mul_zero]
  | more n ih0 ih1 =>
    have d (x : ℝ) : HasDerivAt (fun t => hermiteHe (n+1) (y t))
        ((s*(n+1)) * hermiteHe n (y x)) x := by
      have dy : HasDerivAt y s x := by
        simpa [y] using ((hasDerivAt_id x).const_mul s).const_add (ρ*z)
      convert ((Polynomial.hermite (n+1)).hasDerivAt_aeval (y x)).comp x dy using 1
      all_goals try rfl
      all_goals simp only [hd, hermiteHe, map_mul, Polynomial.aeval_C, map_add, map_natCast, map_one] <;> ring
    have st := stein _ _ d (hInt _) ((hInt n).const_mul _) (hxInt _)
    rw [integral_const_mul] at st
    have eqn (x : ℝ) : hermiteHe (n+2) (y x) =
        (ρ*z)*hermiteHe (n+1) (y x) + s*(x*hermiteHe (n+1) (y x)) -
        (n+1 : ℝ)*hermiteHe n (y x) := by rw [recH]; dsimp [y]; ring
    simp_rw [eqn]
    rw [integral_sub (f := fun x => (ρ*z)*hermiteHe (n+1) (y x) + s*(x*hermiteHe (n+1) (y x)))
      (g := fun x => (n+1 : ℝ)*hermiteHe n (y x)) (by exact ((hInt (n+1)).const_mul (ρ*z)).add ((hxInt (n+1)).const_mul s))
      ((hInt n).const_mul _), integral_add ((hInt (n+1)).const_mul (ρ*z)) ((hxInt (n+1)).const_mul s)]
    simp only [integral_const_mul, st, ih0, ih1, recH n z, pow_succ]
    linear_combination (ρ^n * (n+1) * hermiteHe n z) * hs

end LeJEPAWorldModel
