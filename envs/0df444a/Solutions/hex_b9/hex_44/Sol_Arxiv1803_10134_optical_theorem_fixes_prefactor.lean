-- Prove2me | solution 1 for Arxiv1803_10134.optical_theorem_fixes_prefactor
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-01T20:15:55.745831+00:00
-- url     : https://prove2.me/submissions/ae7222ea-e77b-4c8f-bf07-e0250f8edcf4

import Mathlib
import Definitions.hex_eb.hex_de.Def_Arxiv1803_10134_Basic

open Complex MeasureTheory Filter Topology
open Arxiv1803_10134

private lemma prefactorB_pos (rho0 cp cs om : ℝ) (hrho0 : 0 < rho0) (hcp : 0 < cp)
    (hcs : 0 < cs) (hom : 0 < om) : 0 < prefactorB rho0 cp cs om := by
  unfold prefactorB
  have hden : 0 < 1 + 2 * (cp / cs) ^ 3 := by positivity
  positivity

private lemma tendsto_sin_div_self_nhdsWithin_zero :
    Tendsto (fun z : ℝ => Real.sin z / z) (𝓝[>] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero_right
  simpa [Real.sin_zero, smul_eq_mul, div_eq_inv_mul] using h

private lemma spherical_bessel_j2_bound {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    |(z ^ 2 * Real.sin z - 3 * Real.sin z + 3 * z * Real.cos z) / z ^ 3| ≤ z ^ 2 / 15 := by
  let h : ℝ → ℝ := fun t => t * Real.cos t - Real.sin t
  have hh_deriv : ∀ t, HasDerivAt h (-t * Real.sin t) t := by
    intro t
    have h1 : HasDerivAt h (1 * Real.cos t + t * (-Real.sin t) - Real.cos t) t :=
      ((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)).sub (Real.hasDerivAt_sin t)
    exact h1.congr_deriv (by ring)
  have hh_bounds : ∀ t ∈ Set.Icc (0 : ℝ) 1, -(t ^ 3 / 3) ≤ h t ∧ h t ≤ 0 := by
    intro t ht
    have hanti : AntitoneOn h (Set.Icc 0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      · exact (continuous_iff_continuousAt.mpr fun x => (hh_deriv x).continuousAt).continuousOn
      · exact fun x _ => (hh_deriv x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hh_deriv x).deriv]
        have hsin : 0 ≤ Real.sin x :=
          Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [Real.two_le_pi, hx.2])
        nlinarith [hx.1]
    have hmono : MonotoneOn (fun x => h x + x ^ 3 / 3) (Set.Icc 0 1) := by
      have hd : ∀ x, HasDerivAt (fun x => h x + x ^ 3 / 3) (-x * Real.sin x + x ^ 2) x := by
        intro x
        have h1 : HasDerivAt (fun x => h x + x ^ 3 / 3) (-x * Real.sin x + 3 * x ^ 2 / 3) x :=
          (hh_deriv x).add ((hasDerivAt_pow 3 x).div_const 3)
        exact h1.congr_deriv (by ring)
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · exact (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn
      · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hd x).deriv]
        have hsin : Real.sin x ≤ x := Real.sin_le hx.1.le
        nlinarith [hx.1]
    have h0 : h 0 = 0 := by simp [h]
    have hle0 : h t ≤ 0 := by simpa [h0] using hanti (Set.left_mem_Icc.mpr zero_le_one) ht ht.1
    have hge : 0 ≤ h t + t ^ 3 / 3 := by
      simpa [h0] using hmono (Set.left_mem_Icc.mpr zero_le_one) ht ht.1
    exact ⟨by linarith, hle0⟩
  let g : ℝ → ℝ := fun t => t ^ 2 * Real.sin t - 3 * Real.sin t + 3 * t * Real.cos t
  have hg_deriv : ∀ t, HasDerivAt g (t * h t) t := by
    intro t
    have h1 : HasDerivAt g
        ((2 * t ^ 1 * Real.sin t + t ^ 2 * Real.cos t - 3 * Real.cos t) +
          (3 * 1 * Real.cos t + 3 * t * (-Real.sin t))) t :=
      (((hasDerivAt_pow 2 t).mul (Real.hasDerivAt_sin t)).sub
        ((Real.hasDerivAt_sin t).const_mul 3)).add
        (((hasDerivAt_id' t).const_mul 3).mul (Real.hasDerivAt_cos t))
    exact h1.congr_deriv (by dsimp [h]; ring)
  have hg_anti : AntitoneOn g (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact (continuous_iff_continuousAt.mpr fun x => (hg_deriv x).continuousAt).continuousOn
    · exact fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hg_deriv x).deriv]
      have hx' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
      nlinarith [(hh_bounds x hx').2, hx.1]
  have hg_mono : MonotoneOn (fun x => g x + x ^ 5 / 15) (Set.Icc 0 1) := by
    have hd : ∀ x, HasDerivAt (fun x => g x + x ^ 5 / 15) (x * h x + x ^ 4 / 3) x := by
      intro x
      have h1 : HasDerivAt (fun x => g x + x ^ 5 / 15) (x * h x + 5 * x ^ 4 / 15) x :=
        (hg_deriv x).add ((hasDerivAt_pow 5 x).div_const 15)
      exact h1.congr_deriv (by ring)
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x).deriv]
      have hx' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
      nlinarith [(hh_bounds x hx').1, hx.1]
  have hg0 : g 0 = 0 := by simp [g]
  have hzIcc : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hz0.le, hz1⟩
  have hgle : g z ≤ 0 := by simpa [hg0] using hg_anti (Set.left_mem_Icc.mpr zero_le_one) hzIcc hz0.le
  have hgge : -(z ^ 5 / 15) ≤ g z := by
    have := hg_mono (Set.left_mem_Icc.mpr zero_le_one) hzIcc hz0.le
    simp [hg0] at this
    linarith
  have hz3 : 0 < z ^ 3 := pow_pos hz0 3
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ hz3]
    nlinarith
  · rw [div_le_iff₀ hz3]
    nlinarith [pow_pos hz0 5]

private lemma tendsto_j2_zero :
    Tendsto (fun z : ℝ => (z ^ 2 * Real.sin z - 3 * Real.sin z + 3 * z * Real.cos z) / z ^ 3)
      (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun z : ℝ => z ^ 2 / 15) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun z : ℝ => z ^ 2 / 15) := by fun_prop
    have h := hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with z hz
  rw [Real.norm_eq_abs]
  exact spherical_bessel_j2_bound hz.1 hz.2.le

private lemma im_cexp_mul_auxF_scalar (z : ℝ) (hz : z ≠ 0) :
    (cexp (I * (z : ℂ)) / (z : ℂ) * (1 + 3 * I / (z : ℂ) - 3 / (z : ℂ) ^ 2)).im =
      (z ^ 2 * Real.sin z - 3 * Real.sin z + 3 * z * Real.cos z) / z ^ 3 := by
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  have h1 : cexp (I * (z : ℂ)) / (z : ℂ) * (1 + 3 * I / (z : ℂ) - 3 / (z : ℂ) ^ 2) =
      cexp (I * (z : ℂ)) * (((z ^ 2 - 3 : ℝ) : ℂ) + ((3 * z : ℝ) : ℂ) * I) / ((z ^ 3 : ℝ) : ℂ) := by
    push_cast
    field_simp [hzC]
    ring
  rw [h1, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm _ (((z ^ 3)⁻¹ : ℝ) : ℂ),
    Complex.im_ofReal_mul]
  have hexp : cexp (I * (z : ℂ)) = (Real.cos z : ℂ) + (Real.sin z : ℂ) * I := by
    rw [mul_comm, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hexp]
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_zero]
  field_simp [hz]
  ring

private lemma im_cexp_div_real (z : ℝ) (hz : z ≠ 0) :
    (cexp (I * (z : ℂ)) / (z : ℂ)).im = Real.sin z / z := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm _ ((z⁻¹ : ℝ) : ℂ), Complex.im_ofReal_mul,
    mul_comm I (z : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [div_eq_inv_mul, Complex.sin_ofReal_re]

private lemma outerC_smul_div_norm_sq {k : ℝ} (hk : 0 < k) {x : Space} (hx : x ≠ 0)
    (a b : Fin 3) :
    (1 - ((3 : ℂ) / (‖k • x‖ : ℂ) ^ 2) • outerC (k • x)) a b =
      ((((if a = b then (1 : ℝ) else 0) - 3 * (x a / ‖x‖) * (x b / ‖x‖)) : ℝ) : ℂ) := by
  have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hknorm : ‖k • x‖ = k * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hk.le]
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hxC : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxnorm
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, outerC,
    Matrix.vecMulVec_apply, PiLp.smul_apply, hknorm]
  split_ifs <;> push_cast <;> field_simp [hkC, hxC]

private lemma tendsto_im_compressive_or_shear (c om : ℝ) (hc : 0 < c) (hom : 0 < om) (sgn : ℝ)
    (a b : Fin 3) :
    Tendsto (fun x : Space =>
      ((cexp (I * ((om / c * ‖x‖ : ℝ) : ℂ)) / ((om / c * ‖x‖ : ℝ) : ℂ)) •
        (1 + (sgn : ℂ) • auxF ((om / c) • x)) : Matrix (Fin 3) (Fin 3) ℂ) a b |>.im)
      (𝓝[≠] 0) (𝓝 (if a = b then 1 else 0)) := by
  have hk : 0 < om / c := div_pos hom hc
  have hnorm_gt : Tendsto (fun x : Space => om / c * ‖x‖) (𝓝[≠] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun x : Space => om / c * ‖x‖) := by fun_prop
      have h := hcont.continuousAt (x := (0 : Space)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using h
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_pos hk (norm_pos_iff.mpr hx)
  have h1 : Tendsto (fun x : Space => Real.sin (om / c * ‖x‖) / (om / c * ‖x‖)) (𝓝[≠] 0) (𝓝 1) :=
    tendsto_sin_div_self_nhdsWithin_zero.comp hnorm_gt
  have h2 : Tendsto (fun x : Space =>
      let z := om / c * ‖x‖
      (z ^ 2 * Real.sin z - 3 * Real.sin z + 3 * z * Real.cos z) / z ^ 3) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_j2_zero.comp hnorm_gt
  have h3 : Tendsto (fun x : Space =>
      sgn * ((let z := om / c * ‖x‖
        (z ^ 2 * Real.sin z - 3 * Real.sin z + 3 * z * Real.cos z) / z ^ 3) *
        ((if a = b then (1 : ℝ) else 0) - 3 * (x a / ‖x‖) * (x b / ‖x‖)))) (𝓝[≠] 0) (𝓝 0) := by
    have h4 : Tendsto (fun x : Space => |sgn| * 4 *
        |(let z := om / c * ‖x‖
          (z ^ 2 * Real.sin z - 3 * Real.sin z + 3 * z * Real.cos z) / z ^ 3)|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (h2.abs.const_mul (|sgn| * 4))
    refine squeeze_zero_norm' ?_ h4
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxa : |x a / ‖x‖| ≤ 1 := by
      rw [abs_div, abs_of_pos (norm_pos_iff.mpr hx), div_le_one (norm_pos_iff.mpr hx)]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x a
    have hxb : |x b / ‖x‖| ≤ 1 := by
      rw [abs_div, abs_of_pos (norm_pos_iff.mpr hx), div_le_one (norm_pos_iff.mpr hx)]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x b
    have hU : |(if a = b then (1 : ℝ) else 0) - 3 * (x a / ‖x‖) * (x b / ‖x‖)| ≤ 4 := by
      calc |(if a = b then (1 : ℝ) else 0) - 3 * (x a / ‖x‖) * (x b / ‖x‖)|
          ≤ |(if a = b then (1 : ℝ) else 0)| + |3 * (x a / ‖x‖) * (x b / ‖x‖)| := abs_sub _ _
        _ ≤ 1 + 3 * |x a / ‖x‖| * |x b / ‖x‖| := by
            have hite : |(if a = b then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
            linarith
        _ ≤ 1 + 3 * 1 * 1 := by nlinarith [abs_nonneg (x a / ‖x‖), abs_nonneg (x b / ‖x‖)]
        _ = 4 := by norm_num
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    set jval : ℝ := |(let z := om / c * ‖x‖
      (z ^ 2 * Real.sin z - 3 * Real.sin z + 3 * z * Real.cos z) / z ^ 3)|
    calc |sgn| * (jval * |(if a = b then (1 : ℝ) else 0) - 3 * (x a / ‖x‖) * (x b / ‖x‖)|)
        ≤ |sgn| * (jval * 4) := by gcongr
      _ = |sgn| * 4 * jval := by ring
  have hsum : Tendsto (fun x : Space =>
      (Real.sin (om / c * ‖x‖) / (om / c * ‖x‖)) * (if a = b then (1 : ℝ) else 0) +
      sgn * ((let z := om / c * ‖x‖
        (z ^ 2 * Real.sin z - 3 * Real.sin z + 3 * z * Real.cos z) / z ^ 3) *
        ((if a = b then (1 : ℝ) else 0) - 3 * (x a / ‖x‖) * (x b / ‖x‖))))
      (𝓝[≠] 0) (𝓝 (if a = b then 1 else 0)) := by
    simpa using (h1.mul_const (if a = b then (1 : ℝ) else 0)).add h3
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hzpos : 0 < om / c * ‖x‖ := mul_pos hk (norm_pos_iff.mpr hx)
  have hknorm : ‖(om / c) • x‖ = om / c * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hk.le]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, auxF]
  rw [mul_add, Complex.add_im]
  congr 1
  · split_ifs
    · rw [mul_one, mul_one, im_cexp_div_real _ hzpos.ne']
    · simp
  · rw [outerC_smul_div_norm_sq hk hx a b, hknorm]
    have hrearr :
        cexp (I * ((om / c * ‖x‖ : ℝ) : ℂ)) / ((om / c * ‖x‖ : ℝ) : ℂ) *
          ((sgn : ℂ) * ((1 + 3 * I / ((om / c * ‖x‖ : ℝ) : ℂ) -
            3 / ((om / c * ‖x‖ : ℝ) : ℂ) ^ 2) *
            ((((if a = b then (1 : ℝ) else 0) - 3 * (x a / ‖x‖) * (x b / ‖x‖)) : ℝ) : ℂ))) =
        (sgn : ℂ) * ((cexp (I * ((om / c * ‖x‖ : ℝ) : ℂ)) / ((om / c * ‖x‖ : ℝ) : ℂ) *
          (1 + 3 * I / ((om / c * ‖x‖ : ℝ) : ℂ) - 3 / ((om / c * ‖x‖ : ℝ) : ℂ) ^ 2)) *
          ((((if a = b then (1 : ℝ) else 0) - 3 * (x a / ‖x‖) * (x b / ‖x‖)) : ℝ) : ℂ)) := by ring
    rw [hrearr, Complex.im_ofReal_mul, Complex.im_mul_ofReal,
      im_cexp_mul_auxF_scalar _ hzpos.ne']

theorem solution (rho0 cp cs om om0 gam0 : ℝ) (hrho0 : 0 < rho0)
    (hcp : 0 < cp) (hcs : 0 < cs) (hom : 0 < om) (hom0 : 0 < om0) (hgam0 : 0 < gam0) :
    ∃ s : ℝ,
      Tendsto (fun x : Space => (greenTensor rho0 cp cs om x 0).map Complex.im) (𝓝[≠] 0)
        (𝓝 (s • (1 : Matrix (Fin 3) (Fin 3) ℝ))) ∧
      ∀ b : ℝ, b ≠ 0 →
        ((polarizability b om0 gam0 om).im = Complex.normSq (polarizability b om0 gam0 om) * s ↔
          b = prefactorB rho0 cp cs om) := by
  have hBpos : 0 < prefactorB rho0 cp cs om := prefactorB_pos rho0 cp cs om hrho0 hcp hcs hom
  refine ⟨(prefactorB rho0 cp cs om)⁻¹, ?_, ?_⟩
  · change Tendsto (fun x : Space => (fun a b : Fin 3 => ((greenTensor rho0 cp cs om x 0).map Complex.im) a b))
      (𝓝[≠] 0) (𝓝 (fun a b : Fin 3 => (((prefactorB rho0 cp cs om)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) a b)))
    rw [tendsto_pi_nhds]
    intro a
    rw [tendsto_pi_nhds]
    intro b
    have hcomp := tendsto_im_compressive_or_shear cp om hcp hom (-1) a b
    have hshear := tendsto_im_compressive_or_shear cs om hcs hom (1 / 2) a b
    have hcomb := (hcomp.add (hshear.const_mul (2 * (cp / cs) ^ 3))).const_mul
      (om / (12 * Real.pi * rho0 * cp ^ 3))
    have hlim : om / (12 * Real.pi * rho0 * cp ^ 3) *
        ((if a = b then (1 : ℝ) else 0) + 2 * (cp / cs) ^ 3 * (if a = b then 1 else 0)) =
        ((prefactorB rho0 cp cs om)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) a b := by
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, prefactorB]
      split_ifs
      · have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
        have hden : 1 + 2 * (cp / cs) ^ 3 ≠ 0 := by positivity
        field_simp [hrho0.ne', hcp.ne', hcs.ne', hom.ne', hpi, hden]
      · ring
    rw [hlim] at hcomb
    refine hcomb.congr fun x => ?_
    simp only [Matrix.map_apply, greenTensor, sub_zero, compressivePart, shearPart,
      Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul,
      Complex.im_ofReal_mul, Complex.add_im]
    congr 1
    congr 1
    · congr 1
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
        smul_eq_mul]
      push_cast
      ring
    · congr 1
      congr 1
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
      push_cast
      ring
  · intro b hb
    set D : ℂ := ((om - om0 : ℝ) : ℂ) + I * ((gam0 / 2 : ℝ) : ℂ)
    have hDnorm : Complex.normSq D = (om - om0) ^ 2 + (gam0 / 2) ^ 2 := by
      simp [D, Complex.normSq_apply]
      ring
    have hDpos : 0 < Complex.normSq D := by
      rw [hDnorm]
      positivity
    have hpol : polarizability b om0 gam0 om = ((b * (-gam0 / 2) : ℝ) : ℂ) / D := by
      simp [polarizability, D]
    have him : (polarizability b om0 gam0 om).im = b * (gam0 / 2) ^ 2 / Complex.normSq D := by
      rw [hpol, Complex.div_im]
      simp [D]
      ring
    have hnsq : Complex.normSq (polarizability b om0 gam0 om) =
        b ^ 2 * (gam0 / 2) ^ 2 / Complex.normSq D := by
      rw [hpol, map_div₀, Complex.normSq_ofReal]
      ring
    rw [him, hnsq]
    have hgam2 : 0 < (gam0 / 2) ^ 2 := by positivity
    constructor
    · intro h
      have h1 : b * (gam0 / 2) ^ 2 = b ^ 2 * (gam0 / 2) ^ 2 * (prefactorB rho0 cp cs om)⁻¹ := by
        have hmul := congr_arg (fun t => t * Complex.normSq D) h
        rw [div_mul_cancel₀ _ hDpos.ne', mul_right_comm, div_mul_cancel₀ _ hDpos.ne'] at hmul
        exact hmul
      have h2 : b * (prefactorB rho0 cp cs om)⁻¹ = 1 := by
        have hfac : b * (gam0 / 2) ^ 2 * (1 - b * (prefactorB rho0 cp cs om)⁻¹) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with hbg | hrest
        · exact absurd hbg (mul_ne_zero hb hgam2.ne')
        · linarith
      have h3 := congr_arg (fun t => t * prefactorB rho0 cp cs om) h2
      rw [mul_assoc, inv_mul_cancel₀ hBpos.ne', mul_one, one_mul] at h3
      exact h3
    · intro h
      rw [h]
      have : prefactorB rho0 cp cs om ^ 2 * (gam0 / 2) ^ 2 / Complex.normSq D * (prefactorB rho0 cp cs om)⁻¹ =
          prefactorB rho0 cp cs om * (gam0 / 2) ^ 2 / Complex.normSq D := by
        field_simp [hBpos.ne', hDpos.ne']
      exact this.symm
