-- Prove2me | solution 1 for LeJEPAWorldModel.mehler_formula
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T17:40:48.468032+00:00
-- url     : https://prove2.me/submissions/ff79e9e5-fb6d-44ff-a6db-4cf7a086cffb

import Mathlib
import Definitions.hex_4d.hex_3c.Def_LeJEPAWorldModel_Basic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace LeJEPAWorldModel

theorem _root_.solution (N : ℕ) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (α β : Fin N → ℕ) :
    ∫ p, multiHermite α p.2 * multiHermite β p.1 ∂ouPairLaw N ρ =
      if α = β then ρ ^ (∑ j, α j) else 0 := by
  classical
  have tensor (f : Fin N → ℝ → ℝ) :
      ∫ x, ∏ i, f i (x i) ∂stdGaussian N = ∏ i, ∫ x, f i x ∂gaussianReal 0 1 :=
    integral_fintype_prod_eq_prod f
  have factors :
      (∏ j, if α j = β j then ρ ^ α j else (0:ℝ)) =
      (if α = β then ρ ^ (∑ j, α j) else 0) := by
    split_ifs with he
    · subst β
      simp [Finset.prod_pow_eq_pow_sum]
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp he
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  let μ := gaussianReal 0 1
  let s := Real.sqrt (1-ρ^2)
  let F (a b : ℕ) (p : ℝ × ℝ) :=
    hermiteNormalized a (ρ*p.1+s*p.2) * hermiteNormalized b p.1
  suffices scalar : ∀ a b, ∫ p, F a b p ∂μ.prod μ = if a=b then ρ^a else 0 by
    have cont (n : ℕ) : Continuous (hermiteNormalized n) := by
      unfold hermiteNormalized hermiteHe
      fun_prop
    have c (α : Fin N → ℕ) : Continuous (multiHermite α) := by
      unfold multiHermite
      fun_prop
    unfold ouPairLaw
    rw [integral_map (by fun_prop) (by exact ((c α).comp continuous_snd |>.mul
      ((c β).comp continuous_fst)).aestronglyMeasurable)]
    let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin N)
    have mp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N) (fun _ => μ) (fun _ => μ)
    unfold stdGaussian
    dsimp only [μ] at mp
    rw [← mp.integral_comp']
    change (∫ p, (∏ j, hermiteNormalized (α j) (ρ * (p j).1 + s * (p j).2)) *
      ∏ j, hermiteNormalized (β j) (p j).1 ∂Measure.pi (fun _ => μ.prod μ)) = _
    simp_rw [← Finset.prod_mul_distrib]
    change (∫ p, ∏ j, F (α j) (β j) (p j) ∂Measure.pi (fun _ => μ.prod μ)) = _
    rw [integral_fintype_prod_eq_prod]
    simp_rw [scalar]
    exact factors
  have contract (k : ℕ) (z : ℝ) : (∫ x, hermiteHe k (ρ*z+s*x) ∂μ) = ρ^k * hermiteHe k z := by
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
  let H := hermiteHe
  have ip (P : Polynomial ℤ) : Integrable (fun x : ℝ => Polynomial.aeval x P) μ := by
    simpa only [Polynomial.eval_map_algebraMap] using polyInt (P.map (algebraMap ℤ ℝ))
  have adj (n : ℕ) (P : Polynomial ℤ) :
      ∫ x, H (n+1) x * Polynomial.aeval x P ∂μ =
      ∫ x, H n x * Polynomial.aeval x P.derivative ∂μ := by
    let A := Polynomial.hermite n
    let U := fun x : ℝ => Polynomial.aeval x A * Polynomial.aeval x P
    let V := fun x : ℝ => Polynomial.aeval x A.derivative * Polynomial.aeval x P
    let W := fun x : ℝ => Polynomial.aeval x A * Polynomial.aeval x P.derivative
    have iU : Integrable U μ := by simpa only [U, map_mul] using ip (A*P)
    have iV : Integrable V μ := by simpa only [V, map_mul] using ip (A.derivative*P)
    have iW : Integrable W μ := by simpa only [W, map_mul] using ip (A*P.derivative)
    have ixU : Integrable (fun x => x*U x) μ := by
      convert ip (Polynomial.X*(A*P)) using 1
      funext x
      rw [map_mul, map_mul, Polynomial.aeval_X]
    have st := stein U (fun x => V x + W x)
      (fun x => (A.hasDerivAt_aeval x).mul (P.hasDerivAt_aeval x)) iU (iV.add iW) ixU
    have he (x : ℝ) : H (n+1) x * Polynomial.aeval x P = x * U x - V x := by
      simp only [H, hermiteHe, Polynomial.hermite_succ n, map_mul, map_sub, Polynomial.aeval_X, U, V, A]
      ring
    simp_rw [he]
    rw [integral_sub ixU iV, st, integral_add iV iW, add_sub_cancel_left]
    rfl
  have zeroH (n : ℕ) : ∫ x, H (n+1) x ∂μ = 0 := by
    simpa [H, hermiteHe] using adj n 1
  have hd (n : ℕ) : (Polynomial.hermite (n+1)).derivative =
      Polynomial.C (n+1 : ℤ) * Polynomial.hermite n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Polynomial.hermite_succ (n+1), Polynomial.derivative_sub,
        Polynomial.derivative_mul, Polynomial.derivative_X, ih,
        Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.hermite_succ n]
      push_cast
      simp only [map_add, map_one]
      ring
  have orth (a b : ℕ) : ∫ x, H a x * H b x ∂μ = if a=b then (a.factorial : ℝ) else 0 := by
    induction a generalizing b with
    | zero =>
      cases b with
      | zero => simp [H, hermiteHe, μ]
      | succ b => simpa only [H, hermiteHe, Polynomial.hermite_zero, map_one, one_mul,
          Nat.zero_ne_add_one, if_false] using zeroH b
    | succ a ih =>
      cases b with
      | zero => simpa [H, hermiteHe] using zeroH a
      | succ b =>
        have eq := adj a (Polynomial.hermite (b+1))
        rw [hd] at eq
        change (∫ x, H (a+1) x * H (b+1) x ∂μ) = _ at eq
        rw [eq]
        have fac (x : ℝ) : H a x * Polynomial.aeval x (Polynomial.C (b+1 : ℤ)*Polynomial.hermite b) =
            (b+1 : ℝ)*(H a x * H b x) := by
          simp only [H, hermiteHe, map_mul, Polynomial.aeval_C, map_add, map_natCast, map_one]
          ring
        simp_rw [fac]
        rw [integral_const_mul, ih]
        by_cases hab : a=b
        · subst b; simp [Nat.factorial_succ]
        · simp [hab]
  intro a b
  let Y (p : ℝ × ℝ) := ρ*p.1+s*p.2
  have mom (n : ℕ) : MemLp Y n (μ.prod μ) := by
    have h := memLp_id_gaussianReal' (μ := 0) (v := 1) (n : ℝ≥0∞) (by simp)
    exact ((h.comp_fst μ).const_mul ρ).add ((h.comp_snd μ).const_mul s)
  have polyL2 (P : Polynomial ℤ) : MemLp (fun p => Polynomial.aeval (Y p) P) 2 (μ.prod μ) := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => simpa only [map_add, Pi.add_def] using hP.add hQ
    | monomial n c =>
      have hn : MemLp (fun p => Y p ^ n) 2 (μ.prod μ) := by
        apply (memLp_two_iff_integrable_sq (by dsimp [Y]; fun_prop)).mpr
        simpa only [← pow_mul, Real.norm_eq_abs, ← abs_pow, Nat.mul_two,
          pow_add, abs_mul_abs_self] using (mom (n*2)).integrable_norm_pow'
      simpa only [Polynomial.aeval_monomial] using hn.const_mul ((algebraMap ℤ ℝ) c)
  have hB : MemLp (fun x : ℝ => H b x) 2 μ := by
    apply (memLp_two_iff_integrable_sq ((Polynomial.hermite b).continuous_aeval.aestronglyMeasurable)).mpr
    convert ip ((Polynomial.hermite b)^2) using 1
    funext x
    rw [map_pow]
  let G (p : ℝ × ℝ) := H a (Y p) * H b p.1
  have iG : Integrable G (μ.prod μ) :=
    ((hB.comp_fst μ).mul' (polyL2 (Polynomial.hermite a)) : MemLp G 1 _).integrable le_rfl
  have raw : ∫ p, G p ∂μ.prod μ = ρ^a*(if a=b then (a.factorial : ℝ) else 0) := by
    rw [integral_prod G iG]
    change (∫ x, ∫ t, H a (ρ*x+s*t) * H b x ∂μ ∂μ) = _
    simp_rw [integral_mul_const, show ∀ x, (∫ t, H a (ρ*x+s*t) ∂μ) = ρ^a*H a x from contract a]
    simp_rw [mul_assoc, integral_const_mul, orth]
  have ef (p : ℝ × ℝ) : F a b p = G p * ((Real.sqrt a.factorial * Real.sqrt b.factorial)⁻¹) := by
    dsimp [F, G, H, hermiteNormalized, Y]
    ring_nf
  simp_rw [ef]
  rw [integral_mul_const, raw]
  split_ifs with eq
  · subst b
    rw [← sq, Real.sq_sqrt (by positivity)]
    have ha : (a.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · ring

end LeJEPAWorldModel
