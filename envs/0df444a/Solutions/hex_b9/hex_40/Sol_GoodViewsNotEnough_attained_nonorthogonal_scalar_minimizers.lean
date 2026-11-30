-- Prove2me | solution 1 for GoodViewsNotEnough.attained_nonorthogonal_scalar_minimizers
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T20:01:45.545531+00:00
-- url     : https://prove2.me/submissions/8d4aa0bf-80dc-4e7f-9255-0abf89676826

import Mathlib
import Definitions.hex_ae.hex_66.Def_GoodViewsNotEnough_Basic

open MeasureTheory Complex

namespace GoodViewsNotEnough

private theorem aetherCheckedSeparation :
    (∀ ν ∈ ({analyticFreq, gridFreq} : Set (Measure ℝ)),
      (∀ b c : ℝ, 1 / 50 < discrepancy ν (twoAtomLaw b c)) ∧
      discrepancy ν (scalarLaw scalarComparator) < 3 / 1000 ∧
      freqMass ν < 251 / 100) ∧
    scalarPred scalarPairLaw scalarComparator = 121 / 400 ∧
    IsLeast (Set.range fun bc : ℝ × ℝ => discrepancy analyticFreq (twoAtomLaw bc.1 bc.2))
      analyticTwoAtomMin ∧
    357 / 16000 < analyticTwoAtomMin ∧ (1 / 50 : ℝ) < 357 / 16000 := by
  have hp : scalarPred scalarPairLaw scalarComparator = 121 / 400 := by
    let w : Fin 4 → ℚ := ![1/10,13/10,-1/10,-13/10]
    let v : Fin 4 → ℚ := ![1,1,-1,-1]
    have hw (i : Fin 4) : (w i : ℝ) = scalarComparator i := by
      fin_cases i <;> norm_num [w,scalarComparator]
    have hv (i : Fin 4) : (v i : ℝ) = scalarScene i := by
      fin_cases i <;> norm_num [v,scalarScene]
    have eq : 1/4 * ∑ i, ∑ j, ((1+v i*v j/2)/16)*(w i-w j)^2 = 121/400 := by
      dsimp only [w,v]; decide +kernel
    simpa only [scalarPred,scalarPairLaw,Rat.cast_sum,Rat.cast_pow,Rat.cast_div,Rat.cast_mul,
      Rat.cast_sub,Rat.cast_add,Rat.cast_ofNat,Rat.cast_one,hw,hv] using congrArg (fun q : ℚ => (q:ℝ)) eq
  have hd : 357 / 16000 < analyticTwoAtomMin := by
    have hz : (2 : ℝ) ^ (-(3 : ℝ) / 14) < 863/1000 := by
      by_contra! H
      have HH := pow_le_pow_left₀ (by norm_num : 0 ≤ (863/1000 : ℝ)) H 14
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at HH
      norm_num at HH
    have ha := Real.sq_sqrt (show 0 ≤ 2 * Real.pi by positivity)
    have hb := Real.sq_sqrt (show 0 ≤ 2 * Real.pi / 3 by positivity)
    have hc := Real.sq_sqrt Real.pi_pos.le
    have hs : 7/4 < Real.sqrt Real.pi := by
      have := Real.pi_gt_d2
      nlinarith [Real.sqrt_nonneg Real.pi]
    have h1 : (707/1000)*Real.sqrt Real.pi < Real.sqrt (2*Real.pi)/2 := by
      by_contra! hh
      nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ Real.sqrt (2*Real.pi)/2) hh, Real.pi_pos]
    have h2 : (816/1000)*Real.sqrt Real.pi < Real.sqrt (2*Real.pi/3) := by
      by_contra! hh
      nlinarith [mul_self_le_mul_self (Real.sqrt_nonneg _) hh, Real.pi_pos]
    unfold analyticTwoAtomMin
    nlinarith [mul_lt_mul_of_pos_left hz (Real.sqrt_pos.2 Real.pi_pos)]
  have atomCF (b c t : ℝ) : charFun (twoAtomLaw b c) t =
      (Complex.exp (t*b*I) + Complex.exp (t*c*I))/2 := by
    rw [charFun_apply_real, twoAtomLaw, integral_smul_measure, integral_add_measure]
    · simp [smul_eq_mul]; ring
    all_goals exact integrable_dirac (by simp)
  have cmpCF (t : ℝ) : charFun (scalarLaw scalarComparator) t =
      (((Real.cos (t/10)+Real.cos (13*t/10))/2 : ℝ) : ℂ) := by
    rw [charFun_apply_real,scalarLaw,integral_finsetSum_measure]
    · simp only [integral_smul_measure,integral_dirac]
      norm_num [scalarComparator, Fin.sum_univ_succ,Complex.real_smul]
      push_cast
      simp only [Complex.cos]
      ring_nf
    · intro j _
      exact (integrable_dirac (by simp)).smul_measure (by norm_num)
  let coeff (m : ℕ) : ℚ := if m % 4 = 0 then 1 else if m % 4 = 2 then -1 else 0
  let poly (imag : Bool) (n : ℕ) (v : ℚ) : ℚ := ∑ m ∈ Finset.range n,
    v^m * (if imag then coeff m else 1) / m.factorial
  let err (n : ℕ) (v : ℚ) := |v|^n / n.factorial * 2
  have approx (imag : Bool) (n : ℕ) (v : ℚ) (hv : |v|/(n+1) ≤ 1/2) :
      |(if imag then Real.cos (v:ℝ) else Real.exp (v:ℝ)) - (poly imag n v : ℝ)| ≤
        (err n v : ℝ) := by
    let w : ℂ := if imag then (v:ℂ)*I else (v:ℂ)
    have hn : ‖w‖ = |(v:ℝ)| := by
      have h : ‖(v:ℂ)‖ = |(v:ℝ)| := Complex.norm_real _
      cases imag <;> simp [w,norm_mul,h]
    have hh := Complex.exp_bound' (x := w) (n := n) (by
      rw [hn]
      have h := (Rat.cast_le (K := ℝ)).mpr hv
      push_cast at h ⊢
      exact h)
    have hh' := (Complex.abs_re_le_norm _).trans hh
    rw [Complex.sub_re,Complex.re_sum,hn] at hh'
    have ic (m : ℕ) : (I^m).re = (coeff m : ℝ) := by
      rw [Complex.I_pow_eq_pow_mod]
      have h : m%4 < 4 := Nat.mod_lt _ (by decide)
      unfold coeff
      interval_cases k : m%4 <;> norm_num [Complex.I_sq,Complex.I_pow_three]
    have id (m : ℕ) : (w^m / (m.factorial:ℂ)).re =
        ((v^m * (if imag then coeff m else 1) / m.factorial : ℚ) : ℝ) := by
      cases imag <;> simp [w,mul_pow,← Complex.ofReal_ratCast,← Complex.ofReal_pow,
        Complex.mul_re,ic] <;> push_cast <;> ring
    simp_rw [id] at hh'
    have ew : (Complex.exp w).re = if imag then Real.cos (v:ℝ) else Real.exp (v:ℝ) := by
      cases imag <;> simp [w,← Complex.ofReal_ratCast,← Complex.ofReal_exp]
    rw [ew] at hh'
    unfold err poly
    push_cast
    push_cast at hh'
    exact hh'
  have enclosure (imag : Bool) (n : ℕ) (v lo hi : ℚ)
      (h : |v|/(n+1) ≤ 1/2 ∧ lo ≤ poly imag n v - err n v ∧ poly imag n v + err n v ≤ hi) :
      (lo:ℝ) ≤ (if imag then Real.cos (v:ℝ) else Real.exp (v:ℝ)) ∧
      (if imag then Real.cos (v:ℝ) else Real.exp (v:ℝ)) ≤ (hi:ℝ) := by
    have he := abs_le.mp (approx imag n v h.1)
    have hl := (Rat.cast_le (K := ℝ)).mpr h.2.1
    have hu := (Rat.cast_le (K := ℝ)).mpr h.2.2
    push_cast at hl hu
    constructor <;> linarith only [he.1,he.2,hl,hu]
  have analytic : (∀ b c : ℝ, 1/50 < discrepancy analyticFreq (twoAtomLaw b c)) ∧ discrepancy analyticFreq (scalarLaw scalarComparator) < 3/1000 ∧ freqMass analyticFreq < 251/100 ∧ IsLeast (Set.range fun bc : ℝ × ℝ => discrepancy analyticFreq (twoAtomLaw bc.1 bc.2)) analyticTwoAtomMin := by
    have centered_bound (q r : ℝ) (hr : r^2 ≤ 2) :
        Real.exp (-(q+r)^2/4) + Real.exp (-(q-r)^2/4) ≤ 2*Real.exp (-r^2/4) := by
      let a := -(q^2+r^2)/4
      let u := q*r/2
      calc
        _ = 2 * Real.exp a * Real.cosh u := by
          rw [Real.cosh_eq]
          have h₁ : -(q+r)^2/4 = a + -u := by dsimp [a,u]; ring
          have h₂ : -(q-r)^2/4 = a + u := by dsimp [a,u]; ring
          rw [h₁,h₂,Real.exp_add,Real.exp_add]
          ring
        _ ≤ 2 * Real.exp a * Real.exp (u^2/2) :=
          mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq u) (by positivity)
        _ = 2 * Real.exp (a + u^2/2) := by rw [Real.exp_add]; ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Real.exp_le_exp.mpr
          dsimp [a,u]
          linarith only [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hr)]
    have tangent (x z : ℝ) (hx : 0 ≤ x) (hz : 0 < z) :
        8*z^7*x - 7*z^8 ≤ x^8 := by
      have h := one_add_mul_sub_le_pow
        (show (-1 : ℝ) ≤ x/z by exact le_trans (by norm_num) (div_nonneg hx hz.le)) 8
      push_cast at h
      field_simp [hz.ne'] at h
      nlinarith only [h]
    have far_bound (q r : ℝ) (hr : 2 ≤ r^2) :
        Real.exp (-(q+r)^2/4) + Real.exp (-(q-r)^2/4) ≤ 2*Real.exp (-2/4) := by
      let k := Real.sqrt (2/r^2)
      have hrp : 0 < r^2 := by linarith
      have hk : k^2 = 2/r^2 := Real.sq_sqrt (by positivity)
      have hkr : (k*r)^2 = 2 := by rw [mul_pow,hk,div_mul_cancel₀ _ hrp.ne']
      have hk1 : k^2 ≤ 1 := by rw [hk, div_le_iff₀ hrp]; linarith
      have shrink (x : ℝ) : Real.exp (-x^2/4) ≤ Real.exp (-(k*x)^2/4) := by
        apply Real.exp_le_exp.mpr
        rw [mul_pow]
        linarith only [mul_nonneg (sub_nonneg.mpr hk1) (sq_nonneg x)]
      have h := centered_bound (k*q) (k*r) hkr.le
      rw [hkr, ← mul_add, ← mul_sub] at h
      exact (add_le_add (shrink _) (shrink _)).trans h
    have mass_an : freqMass analyticFreq < 251/100 := by
      have hfun : gaussCF = fun t : ℝ => Real.exp (-(1/2:ℝ)*t^2) := by
        funext t; unfold gaussCF; congr 1; ring
      rw [freqMass, analyticFreq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        hfun, ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq (by norm_num))
          (ae_of_all _ (fun _ => (Real.exp_pos _).le)), integral_gaussian,
        ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
      apply (Real.sqrt_lt' (by norm_num)).mpr
      linarith only [Real.pi_lt_d4]
    have gaussian_cos (a u : ℝ) (ha : 0 < a) :
        (∫ x : ℝ, Real.exp (-a*x^2) * Real.cos (u*x)) =
          Real.sqrt (Real.pi/a) * Real.exp (-u^2/(4*a)) := by
      let F (x : ℝ) := Complex.exp (-(a:ℂ)*x^2 + (u:ℂ)*I*x + 0)
      have hF : Integrable F := integrable_cexp_quadratic (by simpa using ha) _ _
      have hre (x : ℝ) : (F x).re = Real.exp (-a*x^2) * Real.cos (u*x) := by
        simp [F,Complex.exp_re,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
          ← Complex.ofReal_pow]
      simp_rw [← hre]
      change (∫ x : ℝ, RCLike.re (F x)) = _
      rw [integral_re hF]
      dsimp only [F,RCLike.re_eq_complex_re]
      rw [integral_cexp_quadratic (by simpa using (neg_lt_zero.mpr ha) :
        (-(a:ℂ)).re < 0)]
      have he : (0:ℂ)-((u:ℂ)*I)^2/(4 * -(a:ℂ)) = ((-u^2/(4*a):ℝ):ℂ) := by
        push_cast; rw [mul_pow,Complex.I_sq]; ring
      rw [he,neg_neg]
      norm_cast
      have hc := Complex.ofReal_cpow (show 0 ≤ Real.pi/a by positivity) (y := (1/2:ℝ))
      simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at hc
      rw [Complex.ofReal_div,Real.sqrt_eq_rpow, ← hc, ← Complex.ofReal_mul, Complex.ofReal_re]
    have atom_sq (b c t : ℝ) :
        ‖charFun (twoAtomLaw b c) t - (gaussCF t : ℂ)‖^2 =
          (1+Real.cos ((b-c)*t))/2 -
          gaussCF t*(Real.cos (b*t)+Real.cos (c*t)) + (gaussCF t)^2 := by
      rw [atomCF,Complex.sq_norm,Complex.normSq_apply,sub_mul,Real.cos_sub]
      simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.add_re,Complex.add_im,
        ← Complex.ofReal_mul,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
      rw [mul_comm t b,mul_comm t c]
      nlinarith only [Real.sin_sq_add_cos_sq (b*t),Real.sin_sq_add_cos_sq (c*t)]
    have analytic_integral (f : ℝ → ℝ) : (∫ x, f x ∂analyticFreq) =
        ∫ x, gaussCF x * f x := by
      unfold analyticFreq
      rw [integral_withDensity_eq_integral_toReal_smul (by unfold gaussCF; fun_prop)
        (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
      simp [gaussCF, ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]
    let K (a u t : ℝ) := Real.exp (-a*t^2)*Real.cos (u*t)
    have KI (a u : ℝ) (ha : 0 < a) : Integrable (K a u) := by
      apply (integrable_exp_neg_mul_sq ha).mul_bdd (c := 1) (by fun_prop)
      exact ae_of_all _ (fun x => Real.abs_cos_le_one _)
    have closed (b c : ℝ) : discrepancy analyticFreq (twoAtomLaw b c) =
        Real.sqrt (2*Real.pi)/2 * (1+Real.exp (-(b-c)^2/2)) -
        Real.sqrt Real.pi*(Real.exp (-b^2/4)+Real.exp (-c^2/4)) +
        Real.sqrt (2*Real.pi/3) := by
      rw [discrepancy,analytic_integral]
      have h (t : ℝ) : gaussCF t * ‖charFun (twoAtomLaw b c) t - (gaussCF t : ℂ)‖^2 =
          (K (1/2) 0 t + K (1/2) (b-c) t)/2 - (K 1 b t + K 1 c t) + K (3/2) 0 t := by
        rw [atom_sq]
        simp only [K,zero_mul,Real.cos_zero,mul_one,gaussCF]
        have h1 : Real.exp (-(1 / 2 : ℝ)*t^2) = Real.exp (-t^2/2) := by congr 1; ring
        have h2 : Real.exp (-(1:ℝ)*t^2) = Real.exp (-t^2/2)^2 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        have h3 : Real.exp (-(3/2:ℝ)*t^2) = Real.exp (-t^2/2)^3 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [h1,h2,h3]; ring
      simp_rw [h]
      have hA := (KI (1/2) 0 (by norm_num)).add (KI (1/2) (b-c) (by norm_num))
      have hB := (KI 1 b (by norm_num)).add (KI 1 c (by norm_num))
      erw [integral_add ((hA.div_const 2).sub hB) (KI (3/2) 0 (by norm_num)),
        integral_sub (hA.div_const 2) hB, integral_div, integral_add (KI _ _ (by norm_num)) (KI _ _ (by norm_num)),
        integral_add (KI _ _ (by norm_num)) (KI _ _ (by norm_num))]
      dsimp only [K]
      rw [gaussian_cos _ _ (by norm_num),gaussian_cos _ _ (by norm_num),
        gaussian_cos _ _ (by norm_num),gaussian_cos _ _ (by norm_num),gaussian_cos _ _ (by norm_num)]
      norm_num
      ring_nf
      rw [inv_inv]; ring
    let z := (2:ℝ)^(-(3:ℝ)/14)
    let A := Real.sqrt (2*Real.pi)
    let B := Real.sqrt Real.pi
    let C := Real.sqrt (2*Real.pi/3)
    have hz : 0 < z := Real.rpow_pos_of_pos (by norm_num) _
    have hz14 : z^14 = (1/8:ℝ) := by
      dsimp [z]; rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]; norm_num
    have coef : 4*A*z^7 = 2*B := by
      apply (sq_eq_sq₀ (by dsimp [A]; positivity) (by dsimp [B]; positivity)).mp
      rw [mul_pow,mul_pow,← pow_mul,show 7*2=14 by decide,hz14]
      dsimp [A,B]
      rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt Real.pi_pos.le]; ring
    have rep (q r : ℝ) : discrepancy analyticFreq (twoAtomLaw (q+r) (q-r)) =
        A/2*(1+Real.exp (-r^2/4)^8) -
        B*(Real.exp (-(q+r)^2/4)+Real.exp (-(q-r)^2/4))+C := by
      rw [closed, ← Real.exp_nat_mul]
      have e : -(q+r-(q-r))^2/2 = (8:ℝ)*(-r^2/4) := by ring
      rw [e]; rfl
    have optimum : IsLeast (Set.range fun bc : ℝ × ℝ =>
        discrepancy analyticFreq (twoAtomLaw bc.1 bc.2)) analyticTwoAtomMin := by
      change IsLeast _ (A/2+C-7/4*B*z)
      constructor
      · have hz1 : z ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
        let r := Real.sqrt (-4*Real.log z)
        have hr : r^2 = -4*Real.log z := Real.sq_sqrt (by nlinarith [Real.log_nonpos hz.le hz1])
        have he : Real.exp (-r^2/4) = z := by rw [hr]; ring_nf; exact Real.exp_log hz
        refine ⟨(0+r,0-r),?_⟩
        dsimp only
        rw [rep,zero_add,zero_sub,neg_sq,he]
        linear_combination z / 8 * coef
      · rintro _ ⟨⟨b,c⟩,rfl⟩
        let q := (b+c)/2
        let r := (b-c)/2
        have hb : b = q+r := by dsimp [q,r]; ring
        have hc : c = q-r := by dsimp [q,r]; ring
        change _ ≤ discrepancy analyticFreq (twoAtomLaw b c)
        rw [hb,hc,rep]
        by_cases small : r^2 ≤ 2
        · have h := mul_le_mul_of_nonneg_left (centered_bound q r small) (Real.sqrt_nonneg Real.pi)
          let x := Real.exp (-r^2/4)
          have ht := mul_le_mul_of_nonneg_left (tangent x z (Real.exp_pos _).le hz)
            (show 0 ≤ A/2 by dsimp [A]; positivity)
          change _ ≤ A/2*(1+x^8) - B*_ + C
          change B*_ ≤ B*(2*x) at h
          nlinarith only [ht,h,congrArg (fun v : ℝ => v*x) coef,congrArg (fun v : ℝ => v*z) coef]
        · have h := mul_le_mul_of_nonneg_left (far_bound q r (le_of_not_ge small)) (Real.sqrt_nonneg Real.pi)
          have hzlow : 4/5 ≤ z := by
            by_contra! h
            have := pow_le_pow_left₀ hz.le h.le 14
            rw [hz14] at this; norm_num at this
          have hneg : Real.exp (-2/4) ≤ 2/3 := by
            rw [show (-2/4:ℝ) = -(1/2) by norm_num,Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
            linarith only [Real.add_one_le_exp (1/2)]
          have hh := mul_le_mul_of_nonneg_left (show 2*Real.exp (-2/4) ≤ 7/4*z by linarith only [hzlow,hneg]) (Real.sqrt_nonneg Real.pi)
          change B*_ ≤ B*_ at h hh
          have hex : 0 ≤ A*Real.exp (-r^2/4)^8 := by dsimp [A]; positivity
          nlinarith only [h,hh,hex]
    let aq : Fin 8 → ℚ := ![1/2,1/2,1/2,1/2,1/2,1,1,3/2]
    let uq : Fin 8 → ℚ := ![0,1/5,13/5,-6/5,7/5,1/10,13/10,0]
    let vq : Fin 8 → ℚ := ![1/4,1/8,1/8,1/4,1/4,-1,-1,1]
    let a₀ (i : Fin 8) : ℝ := aq i
    let u₀ (i : Fin 8) : ℝ := uq i
    let v₀ (i : Fin 8) : ℝ := vq i
    have cmp_an_eq : discrepancy analyticFreq (scalarLaw scalarComparator) =
        ∑ i, v₀ i * (Real.sqrt (Real.pi/a₀ i) * Real.exp (-(u₀ i)^2/(4*a₀ i))) := by
      rw [discrepancy,analytic_integral]
      have hk (t : ℝ) : gaussCF t * ‖charFun (scalarLaw scalarComparator) t - (gaussCF t : ℂ)‖^2 =
          ∑ i, v₀ i * K (a₀ i) (u₀ i) t := by
        rw [cmpCF, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,sq_abs]
        norm_num only [Fin.sum_univ_succ,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_succ,
          Finset.univ_eq_empty,Finset.sum_empty,add_zero,K,a₀,u₀,v₀,aq,uq,vq,Rat.cast_div,Rat.cast_one,Rat.cast_zero,Rat.cast_ofNat,Rat.cast_neg,Real.cos_zero,zero_mul,mul_one,gaussCF]
        let x := t/10
        let y := 13*t/10
        have h2 : Real.exp (-(1:ℝ)*t^2) = Real.exp (-t^2/2)^2 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        have h3 : Real.exp (-(3/2:ℝ)*t^2) = Real.exp (-t^2/2)^3 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [h2,h3]
        have hc := Real.two_mul_cos_mul_cos x y
        have ha := Real.cos_sq x
        have hb := Real.cos_sq y
        dsimp only [x,y] at hc ha hb
        ring_nf at hc ha hb ⊢
        linear_combination (Real.exp (t^2*(-1/2)) / 4)*hc +
          (Real.exp (t^2*(-1/2)) / 4)*ha + (Real.exp (t^2*(-1/2)) / 4)*hb
      simp_rw [hk]
      have ha (i : Fin 8) : 0 < a₀ i := by
        have pos : ∀ j, 0 < aq j := by dsimp only [aq]; decide +kernel
        change 0 < (aq i : ℝ)
        exact_mod_cast pos i
      rw [integral_finsetSum _ (fun i _ => (KI _ _ (ha i)).const_mul (v₀ i))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_const_mul, gaussian_cos _ _ (ha i)]
    let sl : Fin 8 → ℚ := ![250662,250662,250662,250662,250662,177245,177245,144720]
    let sh : Fin 8 → ℚ := ![250664,250664,250664,250664,250664,177247,177247,144722]
    let zq (i : Fin 8) := -(uq i)^2/(4*aq i)
    let L (i : Fin 8) := poly false 24 (zq i) - err 24 (zq i)
    let H (i : Fin 8) := poly false 24 (zq i) + err 24 (zq i)
    let V (i : Fin 8) := if 0 ≤ vq i then vq i*(sh i/100000*H i) else vq i*(sl i/100000*L i)
    have tab : ∀ i : Fin 8, 0 < aq i ∧ 0 ≤ sl i ∧ 0 ≤ sh i ∧
        (sl i/100000)^2*aq i ≤ 3141592/1000000 ∧ 3141593/1000000 ≤ (sh i/100000)^2*aq i ∧
        |zq i|/(24+1) ≤ 1/2 ∧ 0 ≤ L i := by
      dsimp only [sl,sh,uq,aq,zq,L,poly,coeff,err]
      decide +kernel
    have cmp_an : discrepancy analyticFreq (scalarLaw scalarComparator) < 3/1000 := by
      rw [cmp_an_eq]
      calc
        _ ≤ ∑ i, (V i : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := tab i
          have api : (3141592/1000000 : ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_d6]
          have bpi : Real.pi ≤ (3141593/1000000 : ℝ) := by linarith only [Real.pi_lt_d6]
          have ha : 0 < (aq i : ℝ) := by exact_mod_cast h1
          have slpos : 0 ≤ (sl i : ℝ) := by exact_mod_cast h2
          have shpos : 0 ≤ (sh i : ℝ) := by exact_mod_cast h3
          have hsl : (sl i:ℝ)/100000 ≤ Real.sqrt (Real.pi/(aq i:ℝ)) := by
            apply (Real.le_sqrt (by positivity) (by positivity)).mpr
            apply (le_div_iff₀ ha).mpr
            exact le_trans (by simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h4) api
          have hsh : Real.sqrt (Real.pi/(aq i:ℝ)) ≤ (sh i:ℝ)/100000 := by
            apply Real.sqrt_le_iff.mpr
            refine ⟨by positivity, (div_le_iff₀ ha).mpr (bpi.trans ?_)⟩
            simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h5
          have he := enclosure false 24 (zq i) (L i) (H i) ⟨h6,le_rfl,le_rfl⟩
          simp only [Bool.false_eq_true,if_false] at he
          dsimp only [v₀,u₀,a₀]
          have hzq : (zq i : ℝ) = -(uq i : ℝ)^2/(4*(aq i:ℝ)) := by simp [zq]
          rw [← hzq]
          unfold V
          split_ifs with hv
          · push_cast
            exact mul_le_mul_of_nonneg_left (mul_le_mul hsh he.2 (Real.exp_pos _).le
              ((Real.sqrt_nonneg _).trans hsh)) (by exact_mod_cast hv)
          · push_cast
            exact mul_le_mul_of_nonpos_left (mul_le_mul hsl he.1 (by exact_mod_cast h7)
              (Real.sqrt_nonneg _)) (by exact_mod_cast (le_of_not_ge hv))
        _ < _ := by
          have h : ∑ i, V i < 3/1000 := by
            dsimp only [V,H,L,sl,sh,zq,aq,uq,vq,poly,err,coeff]
            decide +kernel
          simpa only [Rat.cast_sum,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr h
    exact ⟨fun b c => lt_of_lt_of_le (lt_trans (by norm_num) hd) (optimum.2 ⟨(b,c),rfl⟩),
      cmp_an,mass_an,optimum⟩
  have grid : (∀ b c : ℝ, 1/50 < discrepancy gridFreq (twoAtomLaw b c)) ∧ discrepancy gridFreq (scalarLaw scalarComparator) < 3/1000 ∧ freqMass gridFreq < 251/100 := by
    have wpos (j : Fin 17) : 0 ≤ scalarWeight j := by
      unfold scalarWeight gaussCF
      split_ifs <;> positivity
    have grid_integral (f : ℝ → ℝ) : (∫ x, f x ∂gridFreq) =
        ∑ j, scalarWeight j * f (scalarNode j) := by
      rw [gridFreq, integral_finsetSum_measure]
      · simp [integral_smul_measure,ENNReal.toReal_ofReal (wpos _),smul_eq_mul]
      · intro j _
        exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    let qt (j : Fin 17) : ℚ := 5*((j.val:ℚ)-8)/8
    let x (j : Fin 17) := qt j/10
    let y (j : Fin 17) := 13*qt j/10
    let g (j : Fin 17) := -(qt j)^2/2
    let nx : Fin 17 → ℕ := fun _ => 9
    let ny : Fin 17 → ℕ := fun i => 5 + 4 * (Nat.dist i.val 8)
    let k (i : Fin 17) := Nat.dist i.val 8
    let G (i : Fin 17) := (82257756/100000000:ℚ)^(k i)^2
    let U (i : Fin 17) := (82257757/100000000:ℚ)^(k i)^2
    have gh (i : Fin 17) : (G i : ℝ) ≤ gaussCF (scalarNode i) ∧ gaussCF (scalarNode i) ≤ (U i : ℝ) := by
      have h := enclosure false 10 (-25/128) (82257756/100000000) (82257757/100000000)
        (by dsimp only [poly,coeff,err]; decide +kernel)
      have he : ∀ j, g j = ((k j)^2 : ℕ)*(-25/128) := by
        dsimp only [g,k,qt]; decide +kernel
      have h' := congrArg (fun q : ℚ => (q:ℝ)) (he i)
      simp only [g,qt,Rat.cast_sub,Rat.cast_neg,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] at h'
      change -(scalarNode i)^2/2 = _ at h'
      rw [gaussCF,h',Real.exp_nat_mul]
      simp only [Bool.false_eq_true,if_false,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat] at h
      simp only [G,U,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat]
      exact ⟨pow_le_pow_left₀ (by norm_num) h.1 _,pow_le_pow_left₀ (Real.exp_pos _).le h.2 _⟩
    let P (i : Fin 17) := (poly true (nx i) (x i) + poly true (ny i) (y i))/2 - G i
    let D (i : Fin 17) := |P i| + (err (nx i) (x i) + err (ny i) (y i))/2 + (U i-G i)
    let ub : Fin 17 → ℚ := ![11,38,168,131,88,419,36,213,1,213,36,419,88,131,168,38,11]
    have check_grid : ∀ j : Fin 17,
        |x j|/(nx j+1) ≤ 1/2 ∧ |y j|/(ny j+1) ≤ 1/2 ∧ 
        5/8*U j*(D j)^2 ≤ ub j / 1000000 := by
      dsimp only [x,y,nx,ny,k,U,G,D,P,ub,qt,poly,err,coeff]
      decide +kernel
    have grid_cmp : discrepancy gridFreq (scalarLaw scalarComparator) < 3/1000 := by
      rw [discrepancy,grid_integral]
      simp_rw [cmpCF, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,sq_abs]
      calc
        _ ≤ ∑ j, (ub j : ℝ)/1000000 := by
          apply Finset.sum_le_sum
          intro i _
          obtain ⟨H₁,H₂,H₄⟩ := check_grid i
          have hx := abs_le.mp (approx true _ _ H₁)
          have hy := abs_le.mp (approx true _ _ H₂)
          have hg := gh i
          simp only [if_true,Bool.false_eq_true,if_false] at hx hy
          have hP : ((P i : ℝ)) ≤ |((P i : ℝ))| := le_abs_self _
          have hP' : -|((P i : ℝ))| ≤ ((P i : ℝ)) := neg_abs_le _
          let T := (Real.cos (x i : ℝ)+Real.cos (y i : ℝ))/2-gaussCF (scalarNode i)
          have hD : |T| ≤ (D i : ℝ) := by
            dsimp only [T,D,P] at hP hP' ⊢
            push_cast at hP hP' ⊢
            apply abs_le.mpr
            constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hg.1,hg.2,hP,hP']
          have hU := hg.2
          have hDs := mul_self_le_mul_self (abs_nonneg _) hD
          rw [← sq,sq_abs,← sq] at hDs
          have hmul := mul_le_mul hU hDs (sq_nonneg T) ((Real.exp_pos _).le.trans hU)
          have hcoef : scalarWeight i ≤ 5/8*gaussCF (scalarNode i) := by
            unfold scalarWeight
            split_ifs <;> linarith only [show 0 ≤ gaussCF (scalarNode i) from (Real.exp_pos _).le]
          have hT : (Real.cos (scalarNode i/10)+Real.cos (13*scalarNode i/10))/2-gaussCF (scalarNode i) = T := by
            simp [T,x,y,g,qt,scalarNode,gaussCF]
          rw [hT]
          have hq := (Rat.cast_le (K := ℝ)).mpr H₄
          push_cast at hq
          nlinarith only [mul_le_mul_of_nonneg_right hcoef (sq_nonneg T),hmul,hq]
        _ < _ := by
          have h : ∑ i, ub i/1000000 < 3/1000 := by dsimp only [ub]; decide +kernel
          simpa only [Rat.cast_sum,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr h
    let T (m : ℚ) (n : ℕ) := (Nat.rec (motive := fun _ => ℚ × ℚ)
      (1,m) (fun _ p => (p.2,2*m*p.2-p.1)) n).1
    let E (n : ℕ) := (Nat.rec (motive := fun _ => ℕ × ℕ)
      (0,1) (fun _ p => (p.2,2+2*p.2+p.1)) n).1
    have cheb (s : ℝ) (m w : ℚ) (hm : |(m:ℝ)| ≤ 1) (hw : 0 ≤ (w:ℝ))
        (hc : |Real.cos s - (m:ℝ)| ≤ (w:ℝ)) (n : ℕ) :
        |Real.cos (n*s) - (T m n : ℝ)| ≤ (E n : ℝ)*(w:ℝ) := by
      induction n using Nat.twoStepInduction with
      | zero => simp [T,E]
      | one => simpa [T,E] using hc
      | more n hn hn' =>
        have hrec : Real.cos (((n+2:ℕ):ℝ)*s) =
            2*Real.cos s*Real.cos (((n+1:ℕ):ℝ)*s)-Real.cos (n*s) := by
          have h := Real.two_mul_cos_mul_cos (((n+1:ℕ):ℝ)*s) s
          push_cast at h ⊢
          rw [show ((n:ℝ)+1)*s-s = (n:ℝ)*s by ring,
            show ((n:ℝ)+1)*s+s = ((n:ℝ)+2)*s by ring] at h
          linarith only [h]
        rw [hrec]
        change |_-((2*m*T m (n+1)-T m n:ℚ):ℝ)| ≤ ((2+2*E (n+1)+E n:ℕ):ℝ)*_
        push_cast
        let c := Real.cos (((n+1:ℕ):ℝ)*s)
        have h1 : |(Real.cos s - (m:ℝ))*c| ≤ (w:ℝ) := by
          rw [abs_mul]
          exact (mul_le_mul hc (Real.abs_cos_le_one _) (abs_nonneg _) hw).trans_eq (mul_one _)
        have h2 : |(m:ℝ)*(c-(T m (n+1):ℝ))| ≤ (E (n+1):ℝ)*(w:ℝ) := by
          rw [abs_mul]
          exact (mul_le_mul hm hn' (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
        rw [← Nat.cast_add_one]
        change |2*Real.cos s*c - Real.cos (n*s) - (2*(m:ℝ)*(T m (n+1):ℝ)-(T m n:ℝ))| ≤ _
        apply abs_le.mpr
        constructor <;> linarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,
          (abs_le.mp h2).1,(abs_le.mp h2).2,(abs_le.mp hn).1,(abs_le.mp hn).2]
    have atom_norm (b c t : ℝ) :
        ‖charFun (twoAtomLaw b c) t‖ = |Real.cos ((b-c)*t/2)| := by
      have eq : charFun (twoAtomLaw b c) t =
          Complex.exp (((b+c)*t/2:ℝ)*I) * (Real.cos ((b-c)*t/2):ℝ) := by
        rw [atomCF,Complex.ofReal_cos,Complex.cos]
        push_cast
        rw [mul_div_assoc',mul_add,←Complex.exp_add,←Complex.exp_add]
        congr 2 <;> congr 1 <;> ring
      rw [eq,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    let lo (n : ℕ) : ℚ := (match n with
      | 1 => 822577 | 2 => 457833 | 3 => 172421 | 4 => 43936 | 5 => 7575 | _ => 0)/1000000
    let hi (n : ℕ) := lo n + 1/1000000
    let mid (a b : ℚ) := (a+b)/2
    let wid (a b : ℚ) := (b-a)/2
    let gap (a b : ℚ) (n : ℕ) :=
      max 0 (max (|T (mid a b) n| - E n * wid a b - hi n)
        (lo n - |T (mid a b) n| - E n * wid a b))
    let LB (a b : ℚ) (i : Fin 17) : ℚ :=
      if 1 ≤ k i ∧ k i ≤ 5 then 5/8 * lo (k i) * (gap a b (k i))^2 else 0
    have grid_g (i : Fin 17) (hi' : 1 ≤ k i ∧ k i ≤ 5) :
        (lo (k i):ℝ) ≤ gaussCF (scalarNode i) ∧ gaussCF (scalarNode i) ≤ (hi (k i):ℝ) := by
      have htab : ∀ j : Fin 17, 1 ≤ k j ∧ k j ≤ 5 → lo (k j) ≤ G j ∧ U j ≤ hi (k j) := by
        dsimp only [k,G,U,lo,hi]
        decide +kernel
      have h := htab i hi'
      exact ⟨le_trans (Rat.cast_le.mpr h.1) (gh i).1,(gh i).2.trans (Rat.cast_le.mpr h.2)⟩
    have lower_cell (a b : ℚ) (l r : ℝ) (ha : -1 ≤ a) (hb : b ≤ 1)
        (hs : (a:ℝ) ≤ Real.cos (5*(l-r)/16) ∧ Real.cos (5*(l-r)/16) ≤ (b:ℝ)) :
        ((∑ i, LB a b i : ℚ):ℝ) ≤ discrepancy gridFreq (twoAtomLaw l r) := by
      rw [discrepancy,grid_integral,Rat.cast_sum]
      apply Finset.sum_le_sum
      intro i _
      unfold LB
      split_ifs with hk
      · let s := 5*(l-r)/16
        have aa : (-1:ℝ) ≤ a := by exact_mod_cast ha
        have bb : (b:ℝ) ≤ 1 := by exact_mod_cast hb
        have hmw : |((mid a b):ℝ)| ≤ 1 ∧ 0 ≤ ((wid a b):ℝ) ∧
            |Real.cos s - ((mid a b):ℝ)| ≤ ((wid a b):ℝ) := by
          simp only [mid,wid,Rat.cast_div,Rat.cast_sub,Rat.cast_add,Rat.cast_ofNat,abs_le]
          change (a:ℝ) ≤ Real.cos s ∧ Real.cos s ≤ (b:ℝ) at hs
          exact ⟨⟨by linarith only [aa,hs.1,hs.2],by linarith only [bb,hs.1,hs.2]⟩,
            by linarith only [hs.1,hs.2],⟨by linarith only [hs.1],by linarith only [hs.2]⟩⟩
        have he := cheb s _ _ hmw.1 hmw.2.1 hmw.2.2 (k i)
        have he' := (abs_abs_sub_abs_le_abs_sub _ _).trans he
        have hn : scalarNode i = 5/8*(k i:ℝ) ∨ scalarNode i = -(5/8)*(k i:ℝ) := by
          have signs : ∀ j, qt j = 5/8*(k j:ℚ) ∨ qt j = -(5/8)*(k j:ℚ) := by
            dsimp only [qt,k]; decide +kernel
          have hnode : (qt i:ℝ) = scalarNode i := by simp [qt,scalarNode]
          rw [← hnode]
          rcases signs i with h | h
          · left; simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast] using congrArg (fun q : ℚ => (q:ℝ)) h
          · right; simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast] using congrArg (fun q : ℚ => (q:ℝ)) h
        have hm : ‖charFun (twoAtomLaw l r) (scalarNode i)‖ = |Real.cos ((k i:ℝ)*s)| := by
          rw [atom_norm]
          rcases hn with hn | hn
          · rw [hn]; congr 2; dsimp [s]; ring
          · rw [hn,show (l-r)*(-(5/8)*(k i:ℝ))/2 = -((k i:ℝ)*s) by dsimp [s]; ring,Real.cos_neg]
        have hdif := abs_norm_sub_norm_le (charFun (twoAtomLaw l r) (scalarNode i))
          ((gaussCF (scalarNode i):ℝ):ℂ)
        rw [hm,Complex.norm_real,Real.norm_eq_abs, abs_of_pos (show 0 < gaussCF (scalarNode i) from Real.exp_pos _)] at hdif
        have hg := grid_g i hk
        let noise := ‖charFun (twoAtomLaw l r) (scalarNode i) - (gaussCF (scalarNode i):ℂ)‖
        have hgap : (gap a b (k i):ℝ) ≤ noise := by
          unfold gap
          push_cast
          apply max_le (norm_nonneg _)
          apply max_le <;> linarith only [(abs_le.mp he').1,(abs_le.mp he').2,
            (abs_le.mp hdif).1,(abs_le.mp hdif).2,hg.1,hg.2]
        have ilow : 0 ≤ (gap a b (k i):ℝ) := by exact_mod_cast (le_max_left _ _ : 0 ≤ gap a b (k i))
        have hp := pow_le_pow_left₀ ilow hgap 2
        have hw : scalarWeight i = 5/8*gaussCF (scalarNode i) := by
          have h : i.val ≠ 0 ∧ i.val ≠ 16 := by
            dsimp only [k,Nat.dist] at hk
            omega
          simp [scalarWeight,h.1,h.2]
        rw [hw]
        push_cast
        have H := mul_le_mul hg.1 hp (sq_nonneg _) (Real.exp_pos _).le
        dsimp [noise] at H
        linarith only [H]
      · simpa only [Rat.cast_zero] using mul_nonneg (wpos i) (sq_nonneg _)
    let valid (a : ℚ) (ls : List ℚ) := ls.foldr (fun b (tail : ℚ → Bool) a =>
      decide (-1 ≤ a ∧ b ≤ 1 ∧ 1/50 < ∑ i, LB a b i) && tail b)
      (fun a => decide (1 ≤ a)) a
    have cover (l r : ℝ) (ls : List ℚ) (a : ℚ) (hv : valid a ls = true)
        (hstart : (a:ℝ) ≤ Real.cos (5*(l-r)/16)) (hend : ls = [] → (a:ℝ) < Real.cos (5*(l-r)/16)) :
        1/50 < discrepancy gridFreq (twoAtomLaw l r) := by
      induction ls generalizing a with
      | nil =>
        change decide (1 ≤ a) = true at hv
        have h := of_decide_eq_true hv
        -- A right endpoint is processed in the preceding interval.
        have ha : (1:ℝ) ≤ a := by exact_mod_cast h
        linarith only [ha,hend rfl,Real.cos_le_one (5*(l-r)/16)]
      | cons b bs ih =>
        obtain ⟨h,hv'⟩ := Bool.and_eq_true_iff.mp hv
        obtain ⟨ha,hb,hcert⟩ := of_decide_eq_true h
        by_cases hx : Real.cos (5*(l-r)/16) ≤ (b:ℝ)
        · apply lt_of_lt_of_le _ (lower_cell a b l r ha hb ⟨hstart,hx⟩)
          simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hcert
        · exact ih b hv' (le_of_not_ge hx) (fun _ => lt_of_not_ge hx)
    let ends : List ℚ := ([-960,-928,-920,-916,-914,-912,-910,-909,-908,-907,-906,-905,-904,-903,-902,-901,-900,-899,-898,-896,-894,-892,-890,-888,-884,-880,-876,-872,-868,-864,-860,-856,-848,-840,-832,-816,-800,-768,-704,-640,-512,0,512,640,704,768,800,816,832,840,848,856,860,864,868,872,876,880,884,888,890,892,894,896,898,899,900,901,902,903,904,905,906,907,908,909,910,912,914,916,920,928,960,1024] : List ℤ).map (fun n => (n:ℚ)/1024)
    have certificate : valid (-1) ends = true := by
      dsimp only [valid,ends,LB,lo,hi,k,T,E,mid,wid,gap]
      decide +kernel
    have grid_lower (l r : ℝ) : 1/50 < discrepancy gridFreq (twoAtomLaw l r) :=
      cover l r ends (-1) certificate (by simpa using Real.neg_one_le_cos (5*(l-r)/16)) (by intro h; contradiction)
    have mass_gr : freqMass gridFreq < 251/100 := by
      simp only [freqMass,gridFreq,Measure.finsetSum_apply,Measure.smul_apply,
        Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,mul_one]
      rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
      simp only [ENNReal.toReal_ofReal (wpos _)]
      calc
        _ ≤ ∑ i, (5/8:ℝ)*(U i : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          have he := (gh i).2
          unfold scalarWeight
          split_ifs <;> linarith only [he,show 0 ≤ gaussCF (scalarNode i) from (Real.exp_pos _).le]
        _ < _ := by
          have h : ∑ i, (5/8:ℚ)*U i < 251/100 := by
            dsimp only [U,k]
            decide +kernel
          simpa only [Rat.cast_sum,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr h
    exact ⟨grid_lower,grid_cmp,mass_gr⟩
  refine ⟨?_,hp,analytic.2.2.2,hd,by norm_num⟩
  intro ν hν
  rcases hν with ha | hg
  · subst ν; exact ⟨analytic.1,analytic.2.1,analytic.2.2.1⟩
  · have he : ν = gridFreq := hg
    subst ν; exact grid

end GoodViewsNotEnough

namespace GoodViewsNotEnough

private theorem scalarSoftNonuniqueness :
    ∀ X ∈ ({Set.univ, centeredDomain} : Set (Set (Fin 4 → ℝ))),
      (∀ γ : ℝ, 20 ≤ γ →
        SwapNonuniqueness (detObjective analyticFreq γ) X ∧
        SwapNonuniqueness (detObjective gridFreq γ) X) ∧
      (∀ γ : ℝ, 16 ≤ γ → SwapNonuniqueness (detObjective analyticFreq γ) X) ∧
      (∀ (N : ℕ) (α : ℝ), 0 < α → 121 / 400 < α * (17 * (N : ℝ) / 1000 - 251 / 100) →
        SwapNonuniqueness (iidObjective analyticFreq N α) X ∧
        SwapNonuniqueness (iidObjective gridFreq N α) X) := by
  suffices sep :
    (∀ ν ∈ ({analyticFreq, gridFreq} : Set (Measure ℝ)),
          (∀ b c : ℝ, 1 / 50 < discrepancy ν (twoAtomLaw b c)) ∧
          discrepancy ν (scalarLaw scalarComparator) < 3 / 1000 ∧
          freqMass ν < 251 / 100) ∧
        scalarPred scalarPairLaw scalarComparator = 121 / 400 ∧
        IsLeast (Set.range fun bc : ℝ × ℝ => discrepancy analyticFreq (twoAtomLaw bc.1 bc.2))
          analyticTwoAtomMin ∧
        357 / 16000 < analyticTwoAtomMin ∧ (1 / 50 : ℝ) < 357 / 16000 by
    classical
    intro X hX
    have permPred (x : Fin 4 → ℝ) (T : Equiv.Perm (Fin 4)) :
        scalarPred scalarPairLaw (x ∘ ⇑T) =
        (∑ i, x i ^ 2)/8 - (∑ i, x i)^2/32 -
        (x (T 0)+x (T 1)-x (T 2)-x (T 3))^2/64 := by
      rw [improve]
      simp only [Function.comp_apply]
      rw [Equiv.sum_comp T (fun i => x i ^ 2),Equiv.sum_comp T x]
    have stable (x : Fin 4 → ℝ) (T : Equiv.Perm (Fin 4)) (hx : x ∈ X) : x ∘ ⇑T ∈ X := by
      rcases hX with h | h <;> change X = _ at h <;> subst X
      · trivial
      · change ∑ i, x (T i) = 0
        rwa [Equiv.sum_comp]
    have hw : scalarComparator ∈ X := by
      rcases hX with h | h <;> change X = _ at h <;> subst X
      · trivial
      · change ∑ i, scalarComparator i = 0
        rw [Fin.sum_univ_four]
        change (1/10 : ℝ) + 13/10 + (-1/10) + (-13/10) = 0
        norm_num
    have law2 (x : Fin 4 → ℝ) (h : x 0 = x 1) (k : x 2 = x 3) :
        scalarLaw x = twoAtomLaw (x 1) (x 3) := by
      rw [scalarLaw,Fin.sum_univ_four,twoAtomLaw,h,k,smul_add,← add_smul,add_assoc,← add_smul]
      have e : (4:ENNReal)⁻¹ + 4⁻¹ = 2⁻¹ := by
        apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by norm_num)).mp
        norm_num [ENNReal.toReal_add]
      rw [e]
    have partner (R : Measure ℝ → ℝ) (F : (Fin 4 → ℝ) → ℝ)
        (hF : ∀ x, F x = scalarPred scalarPairLaw x + R (scalarLaw x))
        (att : ∃ x ∈ X, IsMinOn F X x)
        (cmp : ∀ x ∈ X, x 0 = x 1 → x 2 = x 3 → F scalarComparator < F x) :
        SwapNonuniqueness F X := by
      refine ⟨att, ?_⟩
      intro x hx hm
      have splitPair : x 0 ≠ x 1 ∨ x 2 ≠ x 3 := by
        by_contra! h
        exact (cmp x hx h.1 h.2).not_ge (hm hw)
      have pres (T : Equiv.Perm (Fin 4)) (ht : T ∈ sceneSwaps) : F (x ∘ ⇑T) = F x := by
        rw [hF,hF x,swapLaw]
        congr 1
        rw [permPred,improve]
        rcases ht with h | h <;> change T = _ at h <;> subst T <;>
          simp (config := { decide := true }) [Equiv.swap_apply_def] <;> ring
      let U := Equiv.swap (1 : Fin 4) 2
      have hh : F x ≤ F (x ∘ ⇑U) := hm (stable x U hx)
      rw [hF, hF,swapLaw,add_le_add_iff_right] at hh
      have hr : 0 ≤ (x 0 - x 3)*(x 1 - x 2) := by
        rw [permPred, improve] at hh
        simp (config := { decide := true }) [U,Equiv.swap_apply_def] at hh
        linarith only [hh]
      rcases splitPair with h | h
      · let T := Equiv.swap (0 : Fin 4) 1
        have ht : T ∈ sceneSwaps := Or.inl rfl
        refine ⟨T, ht, stable x T hx, pres T ht, ?_, ?_⟩
        · intro he
          exact h (by simpa [T] using (congrFun he 0).symm)
        · intro he
          have e₀ := congrFun he 0
          have e₂ := congrFun he 2
          have e₃ := congrFun he 3
          simp (config := { decide := true }) [T, Equiv.swap_apply_def] at e₀ e₂ e₃
          have hpos := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
          rw [show x 2 = 0 by linarith, show x 3 = 0 by linarith, e₀] at hr
          rw [e₀] at hpos
          nlinarith
      · let T := Equiv.swap (2 : Fin 4) 3
        have ht : T ∈ sceneSwaps := Or.inr rfl
        refine ⟨T, ht, stable x T hx, pres T ht, ?_, ?_⟩
        · intro he
          exact h (by simpa [T] using (congrFun he 2).symm)
        · intro he
          have e₀ := congrFun he 0
          have e₁ := congrFun he 1
          have e₂ := congrFun he 2
          simp (config := { decide := true }) [T, Equiv.swap_apply_def] at e₀ e₁ e₂
          have hpos := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
          rw [show x 0 = 0 by linarith, show x 1 = 0 by linarith, e₂] at hr
          rw [e₂] at hpos
          nlinarith

    have nonnegP (x : Fin 4 → ℝ) : 0 ≤ scalarPred scalarPairLaw x := by
      unfold scalarPred
      apply mul_nonneg (by norm_num)
      apply Finset.sum_nonneg
      intro i _
      apply Finset.sum_nonneg
      intro j _
      apply mul_nonneg _ (sq_nonneg _)
      have hs (k : Fin 4) : |scalarScene k| = 1 := by fin_cases k <;> norm_num [scalarScene]
      have h : |scalarScene i * scalarScene j| = 1 := by rw [abs_mul,hs,hs,one_mul]
      unfold scalarPairLaw
      linarith only [(abs_le.mp h.le).1]
    have jBounds (ν : Measure ℝ) [IsFiniteMeasure ν] (x : Fin 4 → ℝ) :
        0 ≤ selfTerm ν (scalarLaw x) ∧ selfTerm ν (scalarLaw x) ≤ freqMass ν := by
      letI := prob x
      constructor
      · exact integral_nonneg (fun t => sq_nonneg _)
      · calc
          _ ≤ ∫ _, (1:ℝ) ∂ν := by
            apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
            exact ae_of_all _ fun t => by
              have h := norm_charFun_le_one (μ := scalarLaw x) t
              nlinarith [sq_nonneg (1-‖charFun (scalarLaw x) t‖),
                mul_self_le_mul_self (norm_nonneg _) h]
          _ = _ := by simp [freqMass,Measure.real]
    have detPartner (ν : Measure ℝ) (γ d : ℝ) (hg : 0 < γ)
        (hcmp : discrepancy ν (scalarLaw scalarComparator) < 3/1000)
        (hd : ∀ b c, d ≤ discrepancy ν (twoAtomLaw b c))
        (hg2 : 121/400 + γ*(3/1000) < γ*d)
        (att : ∃ x ∈ X, IsMinOn (detObjective ν γ) X x) :
        SwapNonuniqueness (detObjective ν γ) X := by
      apply partner (fun μ => γ * discrepancy ν μ) _ (fun _ => rfl) att
      intro x _ h k
      rw [law2 x h k,sep.2.1]
      linarith only [mul_lt_mul_of_pos_left hcmp hg, hg2,
        mul_le_mul_of_nonneg_left (hd (x 1) (x 3)) hg.le, nonnegP x]
    have iidPartner (ν : Measure ℝ) [IsFiniteMeasure ν] (hv : ν ∈ ({analyticFreq,gridFreq} : Set _))
        (N : ℕ) (α : ℝ) (ha : 0 < α) (hh : 121/400 < α*(17*(N:ℝ)/1000-251/100))
        (att : ∃ x ∈ X, IsMinOn (iidObjective ν N α) X x) :
        SwapNonuniqueness (iidObjective ν N α) X := by
      have hn : 0 < N := by
        by_contra! h
        have : N = 0 := by omega
        subst N
        norm_num at hh
        nlinarith
      obtain ⟨hl,hu,hm⟩ := sep.1 ν hv
      apply partner (fun μ => α * iidEP N ν μ) _ (fun _ => rfl) att
      intro x _ h k
      rw [sep.2.1, @iid_ep_expectation N hn ν _ _ (prob x),
        @iid_ep_expectation N hn ν _ _ (prob scalarComparator)]
      have lb := hl (x 1) (x 3)
      rw [← law2 x h k] at lb
      have e : 17*(N:ℝ)/1000-251/100 <
          ((N:ℝ)*discrepancy ν (scalarLaw x)+freqMass ν-selfTerm ν (scalarLaw x)) -
          ((N:ℝ)*discrepancy ν (scalarLaw scalarComparator)+freqMass ν-selfTerm ν (scalarLaw scalarComparator)) := by
        linarith only [mul_le_mul_of_nonneg_left lb.le (Nat.cast_nonneg N : 0 ≤ (N:ℝ)),
          mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg N : 0 ≤ (N:ℝ)),hm,
          (jBounds ν x).2,(jBounds ν scalarComparator).1]
      linarith only [mul_lt_mul_of_pos_left e ha,hh,nonnegP x]

    letI := finiteA
    letI := finiteG
    suffices att : (∀ ν ∈ ({analyticFreq,gridFreq} : Set _), ∀ γ : ℝ, 0 < γ →
        ∃ x ∈ X, IsMinOn (detObjective ν γ) X x) ∧
        (∀ ν ∈ ({analyticFreq,gridFreq} : Set _), ∀ N : ℕ, 0 < N → ∀ α : ℝ, 0 < α →
        ∃ x ∈ X, IsMinOn (iidObjective ν N α) X x) by
      have an : analyticFreq ∈ ({analyticFreq,gridFreq} : Set _) := Or.inl rfl
      have gr : gridFreq ∈ ({analyticFreq,gridFreq} : Set _) := Or.inr rfl
      have A (γ : ℝ) (hg : 16 ≤ γ) := detPartner analyticFreq γ (357/16000) (by linarith)
        (sep.1 _ an).2.1 (fun b c => sep.2.2.2.1.le.trans (sep.2.2.1.2 ⟨(b,c),rfl⟩))
        (gap γ hg) (att.1 _ an _ (by linarith))
      refine ⟨?_, A, ?_⟩
      · intro γ hg
        exact ⟨A γ (by linarith),detPartner gridFreq γ (1/50) (by linarith) (sep.1 _ gr).2.1
          (fun b c => ((sep.1 _ gr).1 b c).le) (by linarith) (att.1 _ gr _ (by linarith))⟩
      · intro N α ha hh
        have hn : 0 < N := by
          by_contra! h
          have : N = 0 := by omega
          subst N
          norm_num at hh
          nlinarith
        exact ⟨iidPartner _ an N α ha hh (att.2 _ an N hn α ha),
          iidPartner _ gr N α ha hh (att.2 _ gr N hn α ha)⟩
    rcases hX with h | h <;> change X = _ at h <;> subst X
    case inr =>
      constructor
      · intro ν hv γ hg
        haveI : IsFiniteMeasure ν := by rcases hv with h | h <;> change ν = _ at h <;> subst ν <;> assumption
        exact centerMin _ (detC ν γ) fun x => le_add_of_nonneg_right
          (mul_nonneg hg.le (integral_nonneg (fun t => sq_nonneg _)))
      · intro ν hv N hn α ha
        haveI : IsFiniteMeasure ν := by rcases hv with h | h <;> change ν = _ at h <;> subst ν <;> assumption
        apply centerMin _ (iidC ν N hn α)
        intro x
        apply le_add_of_nonneg_right
        apply mul_nonneg ha.le
        apply integral_nonneg
        intro y
        exact mul_nonneg (Nat.cast_nonneg _) (integral_nonneg (fun t => sq_nonneg _))
    case inl =>
      constructor
      · intro ν hv γ hg
        haveI : IsFiniteMeasure ν := by rcases hv with h | h <;> change ν = _ at h <;> subst ν <;> assumption
        apply fullMin _ (detC ν γ) (fun x => le_add_of_nonneg_right
          (mul_nonneg hg.le (integral_nonneg (fun t => sq_nonneg _))))
        rcases hv with e | e <;> change ν = _ at e <;> subst ν
        · right
          intro x a ha
          simpa only [detObjective,ps,add_le_add_iff_left] using
            (show γ * discrepancy analyticFreq (scalarLaw (fun i => x i+a)) ≤ _ from
              mul_le_mul_of_nonneg_left (analyticD x a ha) hg.le)
        · left
          intro x m
          simp only [detObjective,ps,gridD,le_refl]
      · intro ν hv N hn α ha
        haveI : IsFiniteMeasure ν := by rcases hv with h | h <;> change ν = _ at h <;> subst ν <;> assumption
        apply fullMin _ (iidC ν N hn α) (fun x => le_add_of_nonneg_right
          (mul_nonneg ha.le (integral_nonneg (fun y => mul_nonneg (Nat.cast_nonneg N)
            (integral_nonneg (fun t => sq_nonneg _))))))
        have eq (v : Fin 4 → ℝ) := @iid_ep_expectation N hn ν (scalarLaw v) _ (prob v)
        rcases hv with e | e <;> change ν = _ at e <;> subst ν
        · right
          intro x a h
          simp only [iidObjective,eq,ps,js,add_le_add_iff_left]
          gcongr
          exact analyticD x a h
        · left
          intro x m
          simp only [iidObjective,eq,ps,js,gridD,le_refl]
  exact aetherCheckedSeparation
where
  improve (x : Fin 4 → ℝ) : scalarPred scalarPairLaw x =
      (∑ i, x i ^ 2)/8 - (∑ i, x i)^2/32 -
        (x 0 + x 1 - x 2 - x 3)^2/64 := by
    norm_num [scalarPred, scalarPairLaw, scalarScene, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) by rfl] <;> ring
  swapLaw (x : Fin 4 → ℝ) (T : Equiv.Perm (Fin 4)) :
      scalarLaw (x ∘ ⇑T) = scalarLaw x := by
    exact Equiv.sum_comp T (fun i => (4 : ENNReal)⁻¹ • Measure.dirac (x i))
  gap (γ : ℝ) (hg : 16 ≤ γ) : 121/400 + γ*(3/1000) < γ*(357/16000) := by
    linarith

  centerBound (x : Fin 4 → ℝ) (hx : x ∈ centeredDomain) :
      (∑ i, x i ^ 2) ≤ 16 * scalarPred scalarPairLaw x := by
    change ∑ i, x i = 0 at hx
    rw [improve, hx]
    norm_num [Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) by rfl]
    nlinarith only [sq_nonneg (x 0 - x 1), sq_nonneg (x 2 - x 3),
      sq_nonneg (x 0 + x 2), sq_nonneg (x 0 + x 3),
      sq_nonneg (x 1 + x 2), sq_nonneg (x 1 + x 3)]
  centerMin (F : (Fin 4 → ℝ) → ℝ) (hc : Continuous F)
      (hl : ∀ x, scalarPred scalarPairLaw x ≤ F x) :
      ∃ x ∈ centeredDomain, IsMinOn F centeredDomain x := by
    let R := Real.sqrt (16 * F 0)
    let K := centeredDomain ∩ Metric.closedBall (0 : Fin 4 → ℝ) R
    have hcX : IsClosed centeredDomain := isClosed_eq
      (show Continuous (fun x : Fin 4 → ℝ => ∑ i, x i) by fun_prop) continuous_const
    have hk : IsCompact K := (isCompact_closedBall _ _).inter_left hcX
    have h0 : (0 : Fin 4 → ℝ) ∈ K :=
      ⟨by simp [centeredDomain], Metric.mem_closedBall_self (Real.sqrt_nonneg _)⟩
    obtain ⟨x,hx,hm⟩ := hk.exists_isMinOn ⟨0,h0⟩ hc.continuousOn
    refine ⟨x,hx.1,?_⟩
    intro y hy
    by_cases h : F y ≤ F 0
    · apply hm
      refine ⟨hy, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      calc
        _ ≤ ∑ j, y j ^ 2 := Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
        _ ≤ _ := (centerBound y hy).trans (by linarith [hl y])
    · exact (hm h0).trans (le_of_not_ge h)
  ie_nz (t x : ℝ) : ‖Complex.exp (t * x * I)‖ = 1 := by
    have : (t : ℂ) * x * I = ((t * x : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]

  ie_cf {N : ℕ} (y : Fin N → ℝ) (t : ℝ) :
      charFun (empiricalLaw y) t = (N : ℂ)⁻¹ * ∑ n, Complex.exp (t * y n * I) := by
    rw [charFun_apply_real, empiricalLaw, integral_finsetSum_measure]
    · simp [integral_smul_measure, integral_dirac, Finset.mul_sum]
    · intro n _
      have h0 : Integrable (fun x : ℝ => Complex.exp (t * x * I)) (Measure.dirac (y n)) :=
        Integrable.of_bound ((by fun_prop : Continuous fun x : ℝ =>
          Complex.exp (t * x * I)).aestronglyMeasurable) 1 (ae_of_all _ fun x => (ie_nz t x).le)
      exact h0.smul_measure (ENNReal.inv_ne_top.2 (by simpa using (Fin.pos n).ne'))

  ie_int {N : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (F : (Fin N → ℝ) → ℂ)
      (hF : Continuous F) (C : ℝ) (hC : ∀ y, ‖F y‖ ≤ C) :
      Integrable F (Measure.pi fun _ : Fin N => μ) :=
    Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ hC)

  ie_E1 {N : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℝ → ℂ) (n : Fin N) :
      ∫ y, z (y n) ∂(Measure.pi fun _ : Fin N => μ) = ∫ x, z x ∂μ := by
    have h := integral_fintype_prod_eq_prod (μ := fun _ : Fin N => μ)
      (fun i (x : ℝ) => if i = n then z x else 1)
    have hl : ∀ y : Fin N → ℝ, ∏ i, (if i = n then z (y i) else 1) = z (y n) := fun y => by
      rw [Fintype.prod_eq_single n (fun i hi => by simp [hi])]; simp
    have hr : ∏ i, ∫ x, (if i = n then z x else (1:ℂ)) ∂μ = ∫ x, z x ∂μ := by
      rw [Fintype.prod_eq_single n (fun i hi => by simp [hi])]; simp
    simp only [hl, hr] at h; exact h

  ie_E2 {N : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (z w : ℝ → ℂ) (n m : Fin N)
      (hnm : n ≠ m) :
      ∫ y, z (y n) * w (y m) ∂(Measure.pi fun _ : Fin N => μ) = (∫ x, z x ∂μ) * ∫ x, w x ∂μ := by
    have h := integral_fintype_prod_eq_prod (μ := fun _ : Fin N => μ)
      (fun i (x : ℝ) => if i = n then z x else if i = m then w x else 1)
    have hl : ∀ y : Fin N → ℝ, ∏ i, (if i = n then z (y i) else if i = m then w (y i) else 1)
        = z (y n) * w (y m) := fun y => by
      rw [Fintype.prod_eq_mul n m hnm (fun i hi => by simp [hi.1, hi.2])]; simp [hnm.symm]
    have hr : ∏ i, ∫ x, (if i = n then z x else if i = m then w x else (1:ℂ)) ∂μ
        = (∫ x, z x ∂μ) * ∫ x, w x ∂μ := by
      rw [Fintype.prod_eq_mul n m hnm (fun i hi => by simp [hi.1, hi.2])]; simp [hnm.symm]
    simp only [hl, hr] at h; exact h

  ie_sum (N : ℕ) (c : ℂ) :
      ∑ n : Fin N, ∑ m : Fin N, (if n = m then (1:ℂ) else c) = N * (N * c + (1 - c)) := by
    have : ∀ n m : Fin N, (if n = m then (1:ℂ) else c) = c + if n = m then 1 - c else 0 := by
      intro n m; split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, nsmul_eq_mul]
    ring

  ie_pert (N : ℕ) (hN : 0 < N) (μ : Measure ℝ) [IsProbabilityMeasure μ] (t g : ℝ) :
      ∫ y, (N : ℝ) * ‖(N : ℂ)⁻¹ * ∑ n, Complex.exp (t * y n * I) - g‖ ^ 2
          ∂(Measure.pi fun _ : Fin N => μ) =
        N * ‖charFun μ t - g‖ ^ 2 + 1 - ‖charFun μ t‖ ^ 2 := by
    set P := Measure.pi fun _ : Fin N => μ
    obtain ⟨z, hz⟩ : ∃ z : ℝ → ℂ, z = fun x : ℝ => Complex.exp (t * x * I) := ⟨_, rfl⟩
    have hzx : ∀ x : ℝ, Complex.exp (t * x * I) = z x := fun x => by rw [hz]
    simp only [hzx]
    have hzn : ∀ x, ‖z x‖ = 1 := fun x => by rw [← hzx]; exact ie_nz t x
    have hzc : Continuous z := by rw [hz]; fun_prop
    have hφ : charFun μ t = ∫ x, z x ∂μ := by rw [charFun_apply_real]; simp only [hzx]
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have key : ∀ w : ℂ, ((‖w‖ : ℝ) : ℂ) ^ 2 = w * (starRingEnd ℂ) w := by
      intro w; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    have hpt : ∀ y : Fin N → ℝ,
        (((N : ℝ) * ‖(N : ℂ)⁻¹ * ∑ n, z (y n) - g‖ ^ 2 : ℝ) : ℂ) =
          (N : ℂ)⁻¹ * ∑ n, ∑ m, z (y n) * (starRingEnd ℂ) (z (y m))
            - g * ∑ n, z (y n) - g * ∑ n, (starRingEnd ℂ) (z (y n)) + N * g ^ 2 := by
      intro y
      push_cast
      rw [key]
      simp only [map_sub, map_mul, map_sum, map_inv₀, map_natCast, Complex.conj_ofReal]
      rw [← Finset.sum_mul_sum]
      field_simp
      ring
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, integral_congr_ae (ae_of_all _ hpt)]
    have i1 : ∀ n m : Fin N, Integrable (fun y : Fin N → ℝ =>
        z (y n) * (starRingEnd ℂ) (z (y m))) P := fun n m =>
      ie_int μ _ (by fun_prop) 1 (fun y => by simp [hzn])
    have i2 : ∀ n : Fin N, Integrable (fun y : Fin N → ℝ => z (y n)) P := fun n =>
      ie_int μ _ (by fun_prop) 1 (fun y => by simp [hzn])
    have i3 : ∀ n : Fin N, Integrable (fun y : Fin N → ℝ => (starRingEnd ℂ) (z (y n))) P := fun n =>
      ie_int μ _ (by fun_prop) 1 (fun y => by simp [hzn])
    have ia : Integrable (fun y : Fin N → ℝ =>
        (N : ℂ)⁻¹ * ∑ n, ∑ m, z (y n) * (starRingEnd ℂ) (z (y m))) P :=
      (integrable_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ => i1 n m).const_mul _
    have ib : Integrable (fun y : Fin N → ℝ => (g : ℂ) * ∑ n, z (y n)) P :=
      (integrable_finsetSum _ fun n _ => i2 n).const_mul _
    have ic : Integrable (fun y : Fin N → ℝ => (g : ℂ) * ∑ n, (starRingEnd ℂ) (z (y n))) P :=
      (integrable_finsetSum _ fun n _ => i3 n).const_mul _
    have iab : Integrable (fun y : Fin N → ℝ =>
        (N : ℂ)⁻¹ * ∑ n, ∑ m, z (y n) * (starRingEnd ℂ) (z (y m)) - g * ∑ n, z (y n)) P := ia.sub ib
    have iabc : Integrable (fun y : Fin N → ℝ =>
        (N : ℂ)⁻¹ * ∑ n, ∑ m, z (y n) * (starRingEnd ℂ) (z (y m)) - g * ∑ n, z (y n)
          - g * ∑ n, (starRingEnd ℂ) (z (y n))) P := iab.sub ic
    rw [integral_add iabc (integrable_const _), integral_sub iab ic, integral_sub ia ib,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finsetSum _ (fun n _ => integrable_finsetSum _ fun m _ => i1 n m),
      integral_finsetSum _ (fun n _ => i2 n), integral_finsetSum _ (fun n _ => i3 n)]
    have e2 : ∀ n m : Fin N, ∫ y, z (y n) * (starRingEnd ℂ) (z (y m)) ∂P =
        if n = m then 1 else (charFun μ t) * (starRingEnd ℂ) (charFun μ t) := by
      intro n m
      split_ifs with h
      · subst h
        have : ∀ y : Fin N → ℝ, z (y n) * (starRingEnd ℂ) (z (y n)) = 1 := by
          intro y; rw [← key, hzn]; simp
        simp [this]
      · rw [ie_E2 μ z (fun x => (starRingEnd ℂ) (z x)) n m h, integral_conj, hφ]
    have e2' : ∀ n : Fin N, ∫ a, ∑ m, z (a n) * (starRingEnd ℂ) (z (a m)) ∂P =
        ∑ m, (if n = m then 1 else (charFun μ t) * (starRingEnd ℂ) (charFun μ t)) := fun n => by
      rw [integral_finsetSum _ (fun m _ => i1 n m)]; exact Finset.sum_congr rfl fun m _ => e2 n m
    simp only [e2']
    rw [ie_sum]
    have e1 : ∀ i : Fin N, ∫ a, z (a i) ∂P = charFun μ t := fun i => by rw [hφ]; exact ie_E1 μ z i
    simp only [integral_conj, e1]
    simp only [ie_E1 μ z, ie_E1 μ (fun x => (starRingEnd ℂ) (z x)), integral_conj, ← hφ,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, integral_const,
      probReal_univ, one_smul]
    push_cast
    rw [key, key]
    simp only [map_sub, Complex.conj_ofReal]
    field_simp
    ring

  iid_ep_expectation (N : ℕ) (hN : 0 < N) (ν μ : Measure ℝ) [IsFiniteMeasure ν]
      [IsProbabilityMeasure μ] :
      iidEP N ν μ = N * discrepancy ν μ + freqMass ν - selfTerm ν μ := by
    set P := Measure.pi fun _ : Fin N => μ
    have hg1 : ∀ t, |gaussCF t| ≤ 1 := by
      intro t; unfold gaussCF
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith [sq_nonneg t]
    have hgc : Continuous gaussCF := by unfold gaussCF; fun_prop
    have hb : ∀ (y : Fin N → ℝ) (t : ℝ),
        ‖(N : ℂ)⁻¹ * ∑ n, Complex.exp (t * y n * I)‖ ≤ 1 := by
      intro y t
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have : ‖∑ n, Complex.exp (t * y n * I)‖ ≤ N := by
        calc _ ≤ ∑ n : Fin N, ‖Complex.exp (t * y n * I)‖ := norm_sum_le _ _
          _ = N := by simp [ie_nz]
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      calc (N : ℝ)⁻¹ * ‖∑ n, Complex.exp (t * y n * I)‖ ≤ (N : ℝ)⁻¹ * N :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 1 := inv_mul_cancel₀ hN0.ne'
    set F : (Fin N → ℝ) → ℝ → ℝ := fun y t =>
      (N : ℝ) * ‖(N : ℂ)⁻¹ * ∑ n, Complex.exp (t * y n * I) - (gaussCF t : ℂ)‖ ^ 2 with hF
    have hFb : ∀ y t, ‖F y t‖ ≤ N * 4 := by
      intro y t
      simp only [hF, norm_mul, Real.norm_natCast, norm_pow, norm_norm]
      have h1 : ‖(N : ℂ)⁻¹ * ∑ n, Complex.exp (t * y n * I) - (gaussCF t : ℂ)‖ ≤ 2 := by
        calc _ ≤ ‖(N : ℂ)⁻¹ * ∑ n, Complex.exp (t * y n * I)‖ + ‖(gaussCF t : ℂ)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by
            gcongr
            · exact hb y t
            · rw [Complex.norm_real, Real.norm_eq_abs]; exact hg1 t
          _ = 2 := by norm_num
      have : ‖(N : ℂ)⁻¹ * ∑ n, Complex.exp (t * y n * I) - (gaussCF t : ℂ)‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg ((N : ℂ)⁻¹ * ∑ n, Complex.exp (t * y n * I) - (gaussCF t : ℂ))]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have hFc : Continuous (Function.uncurry F) := by
      simp only [hF]; fun_prop
    have hint : Integrable (Function.uncurry F) (P.prod ν) :=
      Integrable.of_bound hFc.aestronglyMeasurable (N * 4) (ae_of_all _ fun p => hFb p.1 p.2)
    have h1 : iidEP N ν μ = ∫ y, ∫ t, F y t ∂ν ∂P := by
      unfold iidEP epStat discrepancy
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [hF, ie_cf]
      rw [integral_const_mul]
    rw [h1, integral_integral_swap hint]
    have h2 : ∀ t, ∫ y, F y t ∂P = N * ‖charFun μ t - gaussCF t‖ ^ 2 + 1 - ‖charFun μ t‖ ^ 2 :=
      fun t => ie_pert N hN μ t (gaussCF t)
    simp only [h2]
    have hcf : Continuous (charFun μ) := continuous_charFun
    have k1 : Integrable (fun t => ‖charFun μ t - gaussCF t‖ ^ 2) ν := by
      refine Integrable.of_bound (by fun_prop) 4 (ae_of_all _ fun t => ?_)
      have : ‖charFun μ t - gaussCF t‖ ≤ 2 := by
        calc _ ≤ ‖charFun μ t‖ + ‖(gaussCF t : ℂ)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by
            gcongr
            · exact norm_charFun_le_one t
            · rw [Complex.norm_real, Real.norm_eq_abs]; exact hg1 t
          _ = 2 := by norm_num
      rw [norm_pow, norm_norm]
      nlinarith [norm_nonneg (charFun μ t - gaussCF t)]
    have k2 : Integrable (fun t => ‖charFun μ t‖ ^ 2) ν := by
      refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun t => ?_)
      rw [norm_pow, norm_norm]
      have := norm_charFun_le_one (μ := μ) t
      nlinarith [norm_nonneg (charFun μ t)]
    have k4 : Integrable (fun t => (N : ℝ) * ‖charFun μ t - gaussCF t‖ ^ 2) ν := k1.const_mul _
    have k3 : Integrable (fun t => (N : ℝ) * ‖charFun μ t - gaussCF t‖ ^ 2 + 1) ν :=
      k4.add (integrable_const _)
    rw [integral_sub k3 k2, integral_add k4 (integrable_const _), integral_const_mul, integral_const]
    simp [discrepancy, freqMass, selfTerm, Measure.real]

  prob (x : Fin 4 → ℝ) : IsProbabilityMeasure (scalarLaw x) := by
    constructor
    norm_num [scalarLaw,Measure.finsetSum_apply,Measure.smul_apply, Fin.sum_univ_succ]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by norm_num)).mp
    norm_num [ENNReal.toReal_add]
  cf (x : Fin 4 → ℝ) (t : ℝ) :
      charFun (scalarLaw x) t = (4:ℂ)⁻¹ * ∑ i, Complex.exp (t * x i * I) := by
    simpa [scalarLaw, empiricalLaw] using ie_cf x t
  cfp (t : ℝ) : Continuous fun x : Fin 4 → ℝ => charFun (scalarLaw x) t := by
    simp_rw [cf]
    fun_prop
  gc : Continuous gaussCF := by unfold gaussCF; fun_prop
  continuousIntegral (ν : Measure ℝ) [IsFiniteMeasure ν] (g : ℝ → ℂ)
      (hg : Continuous g) (hb : ∀ t, ‖g t‖ ≤ 1) :
      Continuous fun x : Fin 4 → ℝ => ∫ t, ‖charFun (scalarLaw x) t - g t‖ ^ 2 ∂ν := by
    apply continuous_of_dominated (bound := fun _ => 4)
    · intro x
      letI := prob x
      exact ((continuous_charFun.sub hg).norm.pow 2).aestronglyMeasurable
    · intro x
      letI := prob x
      apply ae_of_all
      intro t
      rw [norm_pow,norm_norm]
      have hu := (norm_sub_le (charFun (scalarLaw x) t) (g t)).trans
        (add_le_add (norm_charFun_le_one t) (hb t))
      nlinarith only [hu, norm_nonneg (charFun (scalarLaw x) t - g t),
        mul_nonneg (show 0 ≤ 2 - ‖charFun (scalarLaw x) t - g t‖ by linarith)
          (show 0 ≤ 2 + ‖charFun (scalarLaw x) t - g t‖ by positivity)]
    · exact integrable_const _
    · exact ae_of_all _ (fun t => (((cfp t).sub continuous_const).norm.pow 2))
  cD (ν : Measure ℝ) [IsFiniteMeasure ν] :
      Continuous fun x => discrepancy ν (scalarLaw x) := by
    apply continuousIntegral ν _ (Complex.continuous_ofReal.comp gc)
    intro t
    change ‖(gaussCF t : ℂ)‖ ≤ 1
    rw [Complex.norm_real,Real.norm_eq_abs,gaussCF,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    nlinarith [sq_nonneg t]
  cJ (ν : Measure ℝ) [IsFiniteMeasure ν] :
      Continuous fun x => selfTerm ν (scalarLaw x) := by
    simpa [selfTerm] using continuousIntegral ν (fun _ => 0) continuous_const (by simp)
  cp : Continuous (scalarPred scalarPairLaw) := by unfold scalarPred; fun_prop
  finiteA : IsFiniteMeasure analyticFreq := by
    apply isFiniteMeasure_withDensity_ofReal
    have hg : gaussCF = fun t : ℝ => Real.exp (-(1/2:ℝ)*t^2) := by
      funext t; unfold gaussCF; congr 1; ring
    rw [hg]
    exact (integrable_exp_neg_mul_sq (by norm_num)).2
  finiteG : IsFiniteMeasure gridFreq := by
    constructor
    simp only [gridFreq, Measure.finsetSum_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)
  detC (ν : Measure ℝ) [IsFiniteMeasure ν] (γ : ℝ) :
      Continuous (detObjective ν γ) := cp.add (continuous_const.mul (cD ν))
  iidC (ν : Measure ℝ) [IsFiniteMeasure ν] (N : ℕ) (hn : 0 < N) (α : ℝ) :
      Continuous (iidObjective ν N α) := by
    have h (x : Fin 4 → ℝ) := @iid_ep_expectation N hn ν (scalarLaw x) _ (prob x)
    unfold iidObjective
    simp_rw [h]
    exact cp.add (continuous_const.mul (((continuous_const.mul (cD ν)).add continuous_const).sub (cJ ν)))
  ps (x : Fin 4 → ℝ) (a : ℝ) :
      scalarPred scalarPairLaw ((fun i => x i + a)) = scalarPred scalarPairLaw x := by
    simp [scalarPred]
  cs (x : Fin 4 → ℝ) (a t : ℝ) : charFun (scalarLaw ((fun i => x i + a))) t =
      Complex.exp (t*a*I) * charFun (scalarLaw x) t := by
    rw [cf,cf]
    simp only [Complex.ofReal_add,mul_add,add_mul,Complex.exp_add]
    rw [← Finset.sum_mul]
    ring
  js (ν : Measure ℝ) (x : Fin 4 → ℝ) (a : ℝ) :
      selfTerm ν (scalarLaw ((fun i => x i + a))) = selfTerm ν (scalarLaw x) := by
    simp only [selfTerm,cs,norm_mul,ie_nz,one_mul]
  ppos : 0 < (16*Real.pi/5) := by positivity
  gridD (x : Fin 4 → ℝ) (m : ℤ) :
      discrepancy gridFreq (scalarLaw ((fun i => x i + m*(16*Real.pi/5)))) = discrepancy gridFreq (scalarLaw x) := by
    have gridInt (f : ℝ → ℝ) : (∫ t, f t ∂gridFreq) =
        ∑ j, (ENNReal.ofReal (scalarWeight j)).toReal * f (scalarNode j) := by
      rw [gridFreq,integral_finsetSum_measure]
      · simp only [integral_smul_measure, integral_dirac,smul_eq_mul]
      · intro j _
        exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    simp only [discrepancy,gridInt]
    apply Finset.sum_congr rfl
    intro i _
    rw [cs]
    have he := Complex.exp_int_mul_two_pi_mul_I ((((i:ℕ):ℤ)-8)*m)
    have eq : (scalarNode i : ℂ) * ((m*(16*Real.pi/5):ℝ):ℂ) * I =
        (((((i:ℕ):ℤ)-8)*m:ℤ):ℂ) * (2*Real.pi*I) := by
      simp [scalarNode]; ring
    rw [eq,he,one_mul]
  fullMin (F : (Fin 4 → ℝ) → ℝ) (hc : Continuous F)
      (hl : ∀ x, scalarPred scalarPairLaw x ≤ F x)
      (hs : (∀ x (m : ℤ), F ((fun i => x i + m*(16*Real.pi/5))) ≤ F x) ∨
        (∀ x a, (∀ i, |x i + a| ≤ |x i|) → F ((fun i => x i + a)) ≤ F x)) :
      ∃ x ∈ (Set.univ : Set (Fin 4 → ℝ)), IsMinOn F Set.univ x := by
    have hp := ppos
    let D := Real.sqrt (16*F 0)
    let B := Metric.closedBall (0 : Fin 4 → ℝ) (3*D+(16*Real.pi/5))
    have hD : 0 ≤ D := Real.sqrt_nonneg _
    have h0 : (0 : Fin 4 → ℝ) ∈ B := Metric.mem_closedBall_self (by linarith)
    obtain ⟨z,hz,hm⟩ := (isCompact_closedBall _ _).exists_isMinOn ⟨0,h0⟩ hc.continuousOn
    refine ⟨z,Set.mem_univ _,?_⟩
    intro x _
    by_cases hx : F x ≤ F 0
    · let u := (∑ i, x i)/4
      let y := (fun i => x i + -u)
      have hy : y ∈ centeredDomain := by simp [centeredDomain,y,u,Finset.sum_add_distrib]; ring
      have hb (i : Fin 4) : |x i-u| ≤ D := by
        change |y i| ≤ D
        rw [← Real.sqrt_sq_eq_abs]
        apply Real.sqrt_le_sqrt
        have h := centerBound y hy
        rw [show scalarPred scalarPairLaw y = scalarPred scalarPairLaw x from ps x _] at h
        have h1 : y i ^ 2 ≤ ∑ j, y j ^ 2 := Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
        linarith [hl x]
      have mem (v : Fin 4 → ℝ) (hv : ∀ i, |v i| ≤ 3*D+(16*Real.pi/5)) : v ∈ B := by
        change dist v 0 ≤ _
        rw [dist_zero_right,pi_norm_le_iff_of_nonneg (by linarith)]
        exact hv
      rcases hs with grid | analytic
      · let m : ℤ := -⌊u/(16*Real.pi/5)⌋
        have hu := Int.fract_div_mul_self_mem_Ico (16*Real.pi/5) u ppos
        have he : u + (m:ℝ)*(16*Real.pi/5) = Int.fract (u/(16*Real.pi/5))*(16*Real.pi/5) := by
          rw [← Int.self_sub_floor,sub_mul,div_mul_cancel₀ _ ppos.ne']
          simp [m,sub_eq_add_neg]
        apply (hm (mem ((fun i => x i + m*(16*Real.pi/5))) ?_)).trans (grid x m)
        intro i
        have h := abs_add_le (x i-u) (u+m*(16*Real.pi/5))
        rw [he,abs_of_nonneg hu.1] at h
        change |x i + m*(16*Real.pi/5)| ≤ _
        rw [show x i + m*(16*Real.pi/5) = (x i-u)+(u+m*(16*Real.pi/5)) by ring,he]
        linarith [hb i,hu.2]
      · by_cases hu : |u| ≤ 2*D
        · apply hm (mem x ?_)
          intro i
          have h := abs_add_le (x i-u) u
          rw [sub_add_cancel] at h
          linarith [hb i]
        · apply (hm (mem y ?_)).trans (analytic x (-u) ?_)
          · intro i
            change |x i-u| ≤ _
            linarith [hb i]
          · intro i
            have h := abs_add_le (x i) (-(x i-u))
            rw [abs_neg,show x i + -(x i-u) = u by ring] at h
            change |x i-u| ≤ _
            linarith [hb i]
    · exact (hm h0).trans (le_of_not_ge hx)

  gaussian_cos (a u : ℝ) (ha : 0 < a) :
      (∫ x : ℝ, Real.exp (-a*x^2) * Real.cos (u*x)) =
        Real.sqrt (Real.pi/a) * Real.exp (-u^2/(4*a)) := by
    let F (x : ℝ) := Complex.exp (-(a:ℂ)*x^2 + (u:ℂ)*I*x + 0)
    have hF : Integrable F := integrable_cexp_quadratic (by simpa using ha) _ _
    have hre (x : ℝ) : (F x).re = Real.exp (-a*x^2) * Real.cos (u*x) := by
      simp [F,Complex.exp_re,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
        ← Complex.ofReal_pow]
    simp_rw [← hre]
    change (∫ x : ℝ, RCLike.re (F x)) = _
    rw [integral_re hF]
    dsimp only [F,RCLike.re_eq_complex_re]
    rw [integral_cexp_quadratic (by simpa using (neg_lt_zero.mpr ha) :
      (-(a:ℂ)).re < 0)]
    have he : (0:ℂ)-((u:ℂ)*I)^2/(4 * -(a:ℂ)) = ((-u^2/(4*a):ℝ):ℂ) := by
      push_cast; rw [mul_pow,Complex.I_sq]; ring
    rw [he,neg_neg]
    norm_cast
    have hc := Complex.ofReal_cpow (show 0 ≤ Real.pi/a by positivity) (y := (1/2:ℝ))
    simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at hc
    rw [Complex.ofReal_div,Real.sqrt_eq_rpow, ← hc, ← Complex.ofReal_mul, Complex.ofReal_re]
  analytic_integral (f : ℝ → ℝ) : (∫ x, f x ∂analyticFreq) =
      ∫ x, gaussCF x * f x := by
    unfold analyticFreq
    rw [integral_withDensity_eq_integral_toReal_smul (by unfold gaussCF; fun_prop)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    simp [gaussCF, ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]
  cross (x : Fin 4 → ℝ) :
      (∫ t, gaussCF t * (charFun (scalarLaw x) t).re ∂analyticFreq) =
      (∑ i, Real.sqrt Real.pi * Real.exp (-(x i)^2/4))/4 := by
    rw [analytic_integral]
    have h (t : ℝ) : gaussCF t * (gaussCF t * (charFun (scalarLaw x) t).re) =
        (∑ i, Real.exp (-1*t^2) * Real.cos (x i*t))/4 := by
      rw [cf]
      have reCF : (charFun (scalarLaw x) t).re = (∑ i, Real.cos (x i*t))/4 := by
        rw [cf]
        simp only [Fin.sum_univ_four,Complex.add_re, ← Complex.ofReal_mul,
          show (4:ℂ)⁻¹ = ((1/4:ℝ):ℂ) by norm_num,Complex.re_ofReal_mul,
          Complex.exp_ofReal_mul_I_re,mul_comm t]
        ring
      rw [← cf,reCF, ← Finset.mul_sum]
      have e : Real.exp (-1*t^2) = gaussCF t * gaussCF t := by
        unfold gaussCF; rw [← Real.exp_add]; congr 1; ring
      rw [e]
      ring
    simp_rw [h]
    rw [integral_div,integral_finsetSum]
    · simp_rw [gaussian_cos 1 _ (by norm_num)]
      simp
    · intro i _
      exact (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)).mul_bdd (c := 1)
        (by fun_prop) (ae_of_all _ fun t => Real.abs_cos_le_one _)
  analyticD (x : Fin 4 → ℝ) (a : ℝ) (ha : ∀ i, |x i+a| ≤ |x i|) :
      discrepancy analyticFreq (scalarLaw ((fun i => x i + a))) ≤ discrepancy analyticFreq (scalarLaw x) := by
    letI := finiteA
    let y := (fun i => x i + a)
    have ex (v : Fin 4 → ℝ) :
        discrepancy analyticFreq (scalarLaw v) =
        selfTerm analyticFreq (scalarLaw v) -
        2*(∫ t, gaussCF t * (charFun (scalarLaw v) t).re ∂analyticFreq) +
        ∫ t, gaussCF t ^ 2 ∂analyticFreq := by
      letI := prob v
      have hgc := gc
      have hc : Continuous (charFun (scalarLaw v)) := continuous_charFun
      have gb (t : ℝ) : |gaussCF t| ≤ 1 := by
        rw [gaussCF,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
        nlinarith [sq_nonneg t]
      have hJ : Integrable (fun t => ‖charFun (scalarLaw v) t‖^2) analyticFreq := by
        apply Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun t => ?_)
        rw [norm_pow,norm_norm]
        simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le_one (μ := scalarLaw v) t) 2
      have hC : Integrable (fun t => gaussCF t ^ 2) analyticFreq := by
        apply Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun t => ?_)
        rw [norm_pow,Real.norm_eq_abs]
        simpa using pow_le_pow_left₀ (abs_nonneg _) (gb t) 2
      have hX : Integrable (fun t => gaussCF t * (charFun (scalarLaw v) t).re) analyticFreq := by
        apply Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun t => ?_)
        rw [Real.norm_eq_abs,abs_mul]
        exact (mul_le_mul (gb _) ((Complex.abs_re_le_norm _).trans (norm_charFun_le_one _))
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have pt (t : ℝ) : ‖charFun (scalarLaw v) t - (gaussCF t:ℂ)‖^2 =
          ‖charFun (scalarLaw v) t‖^2 - 2*(gaussCF t * (charFun (scalarLaw v) t).re) + gaussCF t^2 := by
        simp [Complex.sq_norm,Complex.normSq_apply]; ring
      simp only [discrepancy,pt,selfTerm]
      erw [integral_add (hJ.sub (hX.const_mul 2)) hC,integral_sub hJ (hX.const_mul 2),integral_const_mul]
    rw [ex,ex,js,cross,cross]
    have hle : (∑ i, Real.sqrt Real.pi * Real.exp (-(x i)^2/4)) ≤
        ∑ i, Real.sqrt Real.pi * Real.exp (-(((fun i => x i + a)) i)^2/4) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      apply Real.exp_le_exp.mpr
      have hsq := sq_le_sq.mpr (ha i)
      linarith
    linarith

end GoodViewsNotEnough

namespace GoodViewsNotEnough

theorem _root_.solution :
    (∃ x ∈ centeredDomain, IsMinOn (scalarObjective scalarPairLaw) centeredDomain x) ∧
    (∀ x ∈ centeredDomain, IsMinOn (scalarObjective scalarPairLaw) centeredDomain x →
      x 0 ≠ x 1 ∨ x 2 ≠ x 3) ∧
    (∀ x ∈ centeredDomain, IsMinOn (scalarObjective scalarPairLaw) centeredDomain x →
      ∃ T ∈ sceneSwaps, x ∘ ⇑T ∈ centeredDomain ∧
        IsMinOn (scalarObjective scalarPairLaw) centeredDomain (x ∘ ⇑T) ∧
        scalarObjective scalarPairLaw (x ∘ ⇑T) = scalarObjective scalarPairLaw x ∧
        x ∘ ⇑T ≠ x ∧ x ∘ ⇑T ≠ -x) := by
  classical
  have h : SwapNonuniqueness (scalarObjective scalarPairLaw) centeredDomain :=
    ((scalarSoftNonuniqueness centeredDomain (by simp)).2.2 1024 (1/49) (by norm_num) (by norm_num)).2
  refine ⟨h.1, ?_, ?_⟩
  · intro x hx hm
    obtain ⟨T,hT,_,_,hne,_⟩ := h.2 x hx hm
    by_contra! he
    apply hne
    rcases hT with hT | hT
    · change T = Equiv.swap 0 1 at hT
      subst T
      funext i
      fin_cases i <;> simp (config := { decide := true }) [Function.comp_apply, Equiv.swap_apply_def, he.1, he.2]
    · change T = Equiv.swap 2 3 at hT
      subst T
      funext i
      fin_cases i <;> simp (config := { decide := true }) [Function.comp_apply, Equiv.swap_apply_def, he.1, he.2]
  · intro x hx hm
    obtain ⟨T,hT,hy,he,hne,hneg⟩ := h.2 x hx hm
    refine ⟨T,hT,hy,?_,he,hne,hneg⟩
    intro y hy'
    change scalarObjective scalarPairLaw (x ∘ ⇑T) ≤ scalarObjective scalarPairLaw y
    rw [he]
    exact hm hy'

end GoodViewsNotEnough
