-- Prove2me | solution 1 for FourierNeuralOperator.fno_approximates_inverse_dft
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T22:44:07.835108+00:00
-- url     : https://prove2.me/submissions/685d199f-8a3b-46ab-a1ce-4f544c718894

import Mathlib
import Definitions.hex_21.hex_3a.Def_FourierNeuralOperator_Basic

open MeasureTheory Filter Topology

namespace FourierNeuralOperator

theorem _root_.solution {d : ℕ} (σ : ℝ → ℝ) (hσ : IsActivation σ)
    (B : ℝ) (hB : 0 < B) (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Nn : FNO d (Fin 2 × freqBox d N) (Fin 1),
      ∀ v : TorusFun d (Fin 1), IsTrigPoly N v → l2Norm v ≤ ENNReal.ofReal B →
        l2Norm (v - Nn.eval σ (fun _ p =>
          if p.1 = 0 then (fourierCoeff v p.2.1 0).re else (fourierCoeff v p.2.1 0).im))
          ≤ ENNReal.ofReal ε := by
  classical
  by_cases h : B ≤ ε
  · refine ⟨{ lift := 0, depth := 0, modes := 0, R := 0, Q := 0, W := 0, b := 0, P := 0, b_memL2 := fun _ i => Fin.elim0 i }, ?_⟩
    intro v hv hb
    simpa [FNO.eval, Matrix.mulVec, dotProduct, Pi.sub_def] using hb.trans (ENNReal.ofReal_le_ofReal h)
  by_cases hN : N = 0
  · subst N
    have hbox : freqBox d 0 = {0} := by
      ext k
      simp [freqBox, funext_iff]
    let k₀ : freqBox d 0 := ⟨0, by simp [hbox]⟩
    let net : FNO d (Fin 2 × freqBox d 0) (Fin 1) :=
      { lift := 1, depth := 0, modes := 0, R := fun _ j => if j = (0,k₀) then 1 else 0,
        Q := 1, W := 0, b := 0, P := 0, b_memL2 := fun l => Fin.elim0 l }
    refine ⟨net, ?_⟩
    intro v hv hb
    obtain ⟨c, hc⟩ := hv 0
    have hval (x : Fin d → ℝ) : v x 0 = (c 0).re := by
      have := congrArg Complex.re (hc x)
      simpa [hbox, fourierChar, pairing] using this
    have hvol : (volume (torusBox d)).toReal = (2 * Real.pi)^d := by
      simp [torusBox, Real.volume_Icc_pi_toReal (show (0 : Fin d → ℝ) ≤ (fun _ => 2 * Real.pi) from fun _ => Real.two_pi_pos.le)]
    have hcoeff : fourierCoeff v 0 0 = ((c 0).re : ℂ) := by
      simp [fourierCoeff, fourierChar, pairing, hval, Measure.real, hvol, Complex.real_smul]
    have heval (x : Fin d → ℝ) (i : Fin 1) :
        net.eval σ (fun _ (p : Fin 2 × freqBox d 0) => if p.1 = 0 then (fourierCoeff v p.2.1 0).re else (fourierCoeff v p.2.1 0).im) x i = v x i := by
      rw [Subsingleton.elim i 0]
      simp [net, FNO.eval, Matrix.mulVec, dotProduct, ite_mul, k₀, hcoeff, hval]
      rw [Finset.sum_eq_single (0, k₀)]
      · simp [k₀, hcoeff]
      · intro j _ hj
        simp [show j ≠ (0, ⟨0, by simp [hbox]⟩) from hj]
      · simp
    simp [l2Norm, Pi.sub_apply, heval]
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  have intMode (l : ℤ) : (∫ x in Set.Icc (0 : ℝ) T,
      Complex.exp ((l : ℂ) * Complex.I * x)) = if l = 0 then (T : ℂ) else 0 := by
    rw [← setIntegral_congr_set (μ := volume) Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le hT.le]
    by_cases hl : l = 0
    · simp [hl]
    · rw [if_neg hl, integral_exp_mul_complex (mul_ne_zero
          (by exact_mod_cast hl) Complex.I_ne_zero)]
      have hx : (l : ℂ) * Complex.I * (T : ℂ) = l * (2 * Real.pi * Complex.I) := by
        dsimp [T]; push_cast; ring
      simp [hx, Complex.exp_int_mul_two_pi_mul_I]
  have boxMeasure : torusMeasure d = Measure.pi (fun _ : Fin d =>
      (volume : Measure ℝ).restrict (Set.Icc 0 T)) := by
    change (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))).restrict
      (Set.Icc (0 : Fin d → ℝ) (fun _ => T)) = _
    rw [← Set.pi_univ_Icc, Measure.restrict_pi_pi]
    rfl
  have intChar (k : Fin d → ℤ) : (∫ x in torusBox d, fourierChar k x) =
      if k = 0 then (T : ℂ)^d else 0 := by
    have hx (x : Fin d → ℝ) : fourierChar k x =
        ∏ j, Complex.exp ((k j : ℂ) * Complex.I * x j) := by
      unfold fourierChar pairing
      push_cast
      rw [Finset.sum_mul, Complex.exp_sum]
      congr 1
      funext j
      congr 1
      ring
    simp_rw [hx]
    change (∫ x, _ ∂torusMeasure d) = _
    rw [boxMeasure, MeasureTheory.integral_fin_nat_prod_eq_prod
      (fun j (x : ℝ) => Complex.exp ((k j : ℂ) * Complex.I * x))]
    simp_rw [intMode]
    split_ifs with hk
    · simp [hk]
    · obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by simpa [funext_iff] using hk
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  have ortho (k l : Fin d → ℤ) : (((T^d)⁻¹ : ℝ) : ℂ) *
      (∫ x in torusBox d, fourierChar k x * fourierChar (-l) x) =
        if k = l then 1 else 0 := by
    have hx (x) : fourierChar k x * fourierChar (-l) x = fourierChar (k-l) x := by
      unfold fourierChar pairing
      rw [← Complex.exp_add, ← add_mul]
      congr 2
      push_cast
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp
      ring
    simp_rw [hx]
    rw [intChar]
    by_cases heq : k = l
    · simp [heq, hT.ne']
    · simp [heq, sub_ne_zero.mpr heq]
  have charCont (k : Fin d → ℤ) : Continuous (fourierChar k) := by
    unfold fourierChar pairing
    fun_prop
  have inversion (v : TorusFun d (Fin 1)) (hv : IsTrigPoly N v) :
      fourierProj N v = v := by
    funext x i
    obtain ⟨c, hc⟩ := hv i
    have coeff (l : Fin d → ℤ) (hl : l ∈ freqBox d N) : fourierCoeff v l i = c l := by
      unfold fourierCoeff
      simp_rw [hc, Finset.sum_mul, mul_assoc]
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul]
        rw [Finset.mul_sum]
        change (∑ k ∈ freqBox d N, (((T^d)⁻¹ : ℝ) : ℂ) * (c k * _)) = _
        simp_rw [mul_left_comm (((T^d)⁻¹ : ℝ) : ℂ) (c _), ortho]
        simp [hl, mul_ite]
      · intro k _
        exact ((continuous_const.mul ((charCont k).mul (charCont (-l)))).continuousOn.integrableOn_compact isCompact_Icc)
    unfold fourierProj
    rw [Finset.sum_congr rfl (fun k hk => by rw [coeff k hk]), ← hc]
    rfl
  have hdd : ∃ x, deriv (deriv σ) x ≠ 0 := by
    by_contra! hz
    have hC : ContDiff ℝ 2 (deriv σ) := hσ.2.2.deriv' 
    have hc := is_const_of_deriv_eq_zero (hC.differentiable (by norm_num)) hz
    let g := fun x => σ x - deriv σ 0 * x
    have hf := hσ.2.2.differentiable (by norm_num)
    have hg (x : ℝ) : HasDerivAt g 0 x := by
      simpa [g, Pi.sub_def, hc x 0] using ((hf x).hasDerivAt.sub ((hasDerivAt_id x).const_mul (deriv σ 0)))
    have hconst := is_const_of_deriv_eq_zero (fun x => (hg x).differentiableAt) (fun x => (hg x).deriv)
    refine hσ.1 ⟨Polynomial.C (σ 0) + Polynomial.C (deriv σ 0) * Polynomial.X, fun x => ?_⟩
    have hh := hconst x 0
    simp [g] at hh
    simp
    linarith
  have segment (f g : ℝ → ℝ) (hg : ∀ s, HasDerivAt f (g s) s) :
      ∃ s ∈ Set.Ioo (0:ℝ) 1, f 1 - f 0 = g s := by
    obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope (f := f) (f' := g)
      (show (0:ℝ) < 1 by norm_num) (fun s _ => (hg s).continuousAt.continuousWithinAt)
      (fun s _ => hg s)
    exact ⟨s, hs, by simpa using he.symm⟩
  have mixed (a u v : ℝ) : ∃ s ∈ Set.Ioo (0:ℝ) 1, ∃ t ∈ Set.Ioo (0:ℝ) 1,
      σ (a+u+v) - σ (a+u) - (σ (a+v) - σ a) =
        deriv (deriv σ) (a+s*u+t*v) * v * u := by
    have lin (b w s : ℝ) : HasDerivAt (fun t : ℝ => b+t*w) w s := by
      simpa using ((hasDerivAt_id s).mul_const w).const_add b
    have D := hσ.2.2.differentiable (by norm_num)
    have D' : Differentiable ℝ (deriv σ) := (hσ.2.2.deriv' : ContDiff ℝ 2 _).differentiable (by norm_num)
    obtain ⟨s,hs,he⟩ := segment (fun z => σ (a+z*u+v) - σ (a+z*u)) _ (fun z =>
      (((D _).hasDerivAt.comp z ((lin a u z).add_const v)).sub
        ((D _).hasDerivAt.comp z (lin a u z))))
    obtain ⟨t,ht,he'⟩ := segment (fun z => deriv σ (a+s*u+z*v)) _
      (fun z => (D' _).hasDerivAt.comp z (lin (a+s*u) v z))
    refine ⟨s,hs,t,ht,?_⟩
    simp only [one_mul, zero_mul, add_zero, Function.comp_apply, Pi.sub_apply] at he he'
    rw [← he']
    linarith only [he]
  obtain ⟨a, ha⟩ := hdd
  have productApprox (M η : ℝ) (hM : 0 < M) (hη : 0 < η) :
      ∃ h : ℝ, 0 < h ∧ ∀ u v : ℝ, |u| ≤ M → |v| ≤ 1 →
        |(σ (a+h*u+h*v) - σ (a+h*u) - (σ (a+h*v) - σ a)) /
          (deriv (deriv σ) a * h^2) - u*v| ≤ η := by
    let C := deriv (deriv σ)
    have hC : Continuous C := ((hσ.2.2.deriv' : ContDiff ℝ 2 _).deriv' : ContDiff ℝ 1 _).continuous
    have hCa : 0 < |C a| := abs_pos.mpr ha
    obtain ⟨r,hr,H⟩ := (Metric.continuousAt_iff.mp (hC.continuousAt (x := a)))
      (η * |C a| / M) (by positivity)
    let h := r / (2*(M+1))
    have hh : 0 < h := by dsimp [h]; positivity
    refine ⟨h,hh,fun u v hu hv => ?_⟩
    obtain ⟨s,hs,t,ht,E⟩ := mixed a (h*u) (h*v)
    let p := a+s*(h*u)+t*(h*v)
    have rad : dist p a < r := by
      rw [Real.dist_eq]
      change |a+s*(h*u)+t*(h*v)-a| < r
      rw [show a+s*(h*u)+t*(h*v)-a = s*(h*u)+t*(h*v) by ring]
      apply lt_of_le_of_lt (abs_add_le ..)
      simp only [abs_mul, abs_of_pos hh, abs_of_pos hs.1, abs_of_pos ht.1]
      calc
        _ ≤ 1*(h*M)+1*(h*1) := by gcongr <;> first | exact hs.2.le | exact ht.2.le
        _ < r := by dsimp [h]; field_simp; nlinarith
    have err := H rad
    rw [Real.dist_eq] at err
    rw [E]
    change |C p * (h*v) * (h*u) / (C a*h^2) - u*v| ≤ η
    rw [show C p * (h*v) * (h*u) / (C a*h^2) - u*v =
      (C p-C a)*u*v/(C a) by field_simp [show C a ≠ 0 from ha, hh.ne'] <;> ring]
    rw [abs_div, abs_mul, abs_mul, div_le_iff₀ hCa]
    calc
      _ ≤ (η*|C a|/M)*M*1 := by gcongr <;> exact err.le
      _ = _ := by field_simp
  let μ := torusMeasure d
  letI : IsFiniteMeasure μ :=
    ⟨by change torusMeasure d Set.univ < ⊤
        rw [Measure.restrict_apply_univ]
        exact isCompact_Icc.measure_lt_top⟩
  have coefficientBound (v : TorusFun d (Fin 1)) (hv : MemL2 v)
      (hb : l2Norm v ≤ ENNReal.ofReal B) (k : Fin d → ℤ) :
      ‖fourierCoeff v k 0‖ ≤ ((2*Real.pi)^d)⁻¹ * (μ.real Set.univ + B^2) := by
    have hi : Integrable (fun x => v x 0 ^ 2) μ := (hv 0).integrable_sq
    have hs : ∫ x, v x 0 ^ 2 ∂μ ≤ B^2 := by
      apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg B)).mp
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
        ENNReal.ofReal_pow hB.le]
      have hsq := pow_le_pow_left' hb 2
      unfold l2Norm at hsq
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hsq
      simpa [μ, Fin.sum_univ_one] using hsq
    have hmaj := MeasureTheory.norm_integral_le_of_norm_le
      ((integrable_const (1:ℝ) : Integrable (fun _ => (1:ℝ)) μ).add hi)
      (f := fun x => (v x 0 : ℂ) * fourierChar (-k) x)
      (ae_of_all μ fun x => by
        simp only [norm_mul, fourierChar, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, Pi.add_apply]
        nlinarith [sq_nonneg (|v x 0| - 1), sq_abs (v x 0)])
    simp only [Pi.add_apply] at hmaj
    rw [integral_add (integrable_const _) hi, integral_const] at hmaj
    unfold fourierCoeff
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change ‖∫ x, (v x 0 : ℂ) * fourierChar (-k) x ∂μ‖ ≤ _
    exact (by simpa using hmaj : _ ≤ μ.real Set.univ + ∫ x, v x 0 ^ 2 ∂μ).trans
      (add_le_add_right hs _)
  let I := Fin 2 × freqBox d N
  let C := deriv (deriv σ) a
  let mode (j : I) (x : Fin d → ℝ) := if j.1 = 0 then
    (fourierChar j.2.1 x).re else -(fourierChar j.2.1 x).im
  have modeCont (j : I) : Continuous (mode j) := by
    unfold mode
    split_ifs
    · exact Complex.continuous_re.comp (charCont _)
    · exact (Complex.continuous_im.comp (charCont _)).neg
  have modeBound (j : I) (x) : |mode j x| ≤ 1 := by
    have he : ‖fourierChar j.2.1 x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    unfold mode
    split_ifs
    · exact (Complex.abs_re_le_norm _).trans he.le
    · rw [abs_neg]
      exact (Complex.abs_im_le_norm _).trans he.le
  let M := ((2*Real.pi)^d)⁻¹ * (μ.real Set.univ + B^2) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let V := μ.real Set.univ
  let δ := ε / (V+1)
  let η := δ / (Fintype.card I + 1)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨h, hh, happ⟩ := productApprox M η hM hη
  let J := I × Fin 4
  let e := Fintype.equivFin J
  let weight (s : Fin 4) : ℝ := if s = 0 ∨ s = 1 then h else 0
  let bias (j : J) (x : Fin d → ℝ) :=
    a + (if j.2 = 0 ∨ j.2 = 2 then h * mode j.1 x else 0)
  let sign (s : Fin 4) : ℝ := if s = 0 ∨ s = 3 then 1 else -1
  let R : Matrix (Fin (Fintype.card J)) I ℝ := fun l i =>
    if i = (e.symm l).1 then weight (e.symm l).2 else 0
  let Q : Matrix (Fin 1) (Fin (Fintype.card J)) ℝ := fun _ l =>
    sign (e.symm l).2 / (C*h^2)
  let net : FNO d I (Fin 1) := {
    lift := Fintype.card J, depth := 1, modes := 0, R := R, Q := Q, W := fun _ => 1
    b := fun _ x l => bias (e.symm l) x, P := 0
    b_memL2 := by
      intro _ l
      have hc : Continuous (bias (e.symm l)) := by
        unfold bias
        split_ifs
        · exact continuous_const.add (continuous_const.mul (modeCont _))
        · exact continuous_const
      exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
        ((hc.pow 2).continuousOn.integrableOn_compact isCompact_Icc) }
  refine ⟨net, ?_⟩
  intro v hv hb
  let u (j : I) := if j.1 = 0 then (fourierCoeff v j.2.1 0).re else (fourierCoeff v j.2.1 0).im
  have hvL : MemL2 v := by
    intro i
    obtain ⟨c,hc⟩ := hv i
    have cont : Continuous (fun x => v x i) := by
      have eq : (fun x => v x i) = fun x => (∑ k ∈ freqBox d N, c k * fourierChar k x).re :=
        funext fun x => congrArg Complex.re (hc x)
      rw [eq]
      exact Complex.continuous_re.comp (continuous_finsetSum _ fun k _ => continuous_const.mul (charCont k))
    exact (memLp_two_iff_integrable_sq cont.aestronglyMeasurable).2
      ((cont.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
  have hu (j : I) : |u j| ≤ M := by
    have bound := coefficientBound v hvL hb j.2.1
    dsimp [M]
    unfold u
    split_ifs
    · linarith [Complex.abs_re_le_norm (fourierCoeff v j.2.1 0)]
    · linarith [Complex.abs_im_le_norm (fourierCoeff v j.2.1 0)]
  let prod (j : I) (x : Fin d → ℝ) :=
    (σ (a+h*u j+h*mode j x) - σ (a+h*u j) - (σ (a+h*mode j x) - σ a)) / (C*h^2)
  have fourTerms (b t z D : ℝ) :
      (∑ s : Fin 4, (if s = 0 ∨ s = 3 then (1:ℝ) else -1) / D *
        σ ((if s = 0 ∨ s = 1 then t else 0) + (b + if s = 0 ∨ s = 2 then z else 0))) =
      (σ (b+t+z) - σ (b+t) - (σ (b+z) - σ b)) / D := by
    simp [Fin.sum_univ_succ, add_comm, add_left_comm, add_assoc]
    <;> ring
  have eval (x) : net.eval σ (fun _ => u) x 0 = ∑ j, prod j x := by
    let w : TorusFun d (Fin (Fintype.card J)) := fun _ => R.mulVec u
    have layer (l) : net.layer σ 0 w x l =
        σ (weight (e.symm l).2 * u (e.symm l).1 + bias (e.symm l) x) := by
      change σ ((1 : Matrix _ _ ℝ).mulVec (R.mulVec u) l + _ +
        fourierMultiplier 0 0 w x l) = _
      rw [Matrix.one_mulVec]
      have hz : fourierMultiplier 0 0 w x l = 0 := by
        simp only [fourierMultiplier, Pi.zero_apply, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, Complex.zero_re]
      rw [hz, add_zero]
      change σ (R.mulVec u l + bias (e.symm l) x) = _
      simp [R, Matrix.mulVec, dotProduct, ite_mul]
      rw [Finset.sum_eq_single (e.symm l).1]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    change Q.mulVec (net.layer σ 0 w x) 0 = _
    unfold Matrix.mulVec dotProduct
    simp_rw [layer]
    rw [← e.sum_comp]
    change (∑ j : I × Fin 4, _) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    simpa only [Q, Equiv.symm_apply_apply, weight, bias, sign, prod, ite_mul, zero_mul]
      using fourTerms a (h*u j) (h*mode j x) (C*h^2)
  have series (x) : v x 0 = ∑ j : I, u j * mode j x := by
    rw [← congrFun (congrFun (inversion v hv) x) 0]
    unfold fourierProj
    change _ = ∑ j : Fin 2 × freqBox d N, _
    rw [Fintype.sum_prod_type]
    simp [u, mode, Fin.sum_univ_succ, Complex.re_sum, Complex.mul_re,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib, sub_eq_add_neg]
    rw [Finset.sum_attach _ (fun k => (fourierCoeff v k 0).re * (fourierChar k x).re),
      Finset.sum_attach _ (fun k => (fourierCoeff v k 0).im * (fourierChar k x).im),
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have pointwise (x) : |v x 0 - net.eval σ (fun _ => u) x 0| ≤ δ := by
    rw [eval, series, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j : I, η := Finset.sum_le_sum fun j _ => by
        rw [abs_sub_comm]; exact happ _ _ (hu j) (modeBound j x)
      _ = (Fintype.card I : ℝ) * η := by simp
      _ ≤ δ := by
        dsimp [η]
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
  let diff := v - net.eval σ (fun _ => u)
  change l2Norm diff ≤ _
  have hsquare : ∫⁻ x, ∑ i, ENNReal.ofReal (diff x i ^ 2) ∂μ ≤ ENNReal.ofReal (ε^2) := by
    calc
      _ ≤ ∫⁻ _x, ENNReal.ofReal (δ^2) ∂μ := lintegral_mono fun x => by
        rw [Fin.sum_univ_one]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ = |diff x 0|^2 := (sq_abs _).symm
          _ ≤ δ^2 := pow_le_pow_left₀ (abs_nonneg _) (pointwise x) 2
      _ = ENNReal.ofReal (δ^2*V) := by
        rw [lintegral_const, ENNReal.ofReal_mul (sq_nonneg _)]
        simp [V, Measure.real, measure_ne_top]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        dsimp [δ]
        rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg V] : V ≤ (V+1)^2) (sq_nonneg ε)
  have hfinal := ENNReal.rpow_le_rpow hsquare (by norm_num : (0:ℝ) ≤ 1/2)
  rw [ENNReal.ofReal_pow hε.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hfinal
  simpa [l2Norm, μ] using hfinal

end FourierNeuralOperator
