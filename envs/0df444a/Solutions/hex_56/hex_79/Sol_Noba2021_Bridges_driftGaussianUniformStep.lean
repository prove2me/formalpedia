-- Prove2me | solution 1 for Noba2021.Bridges.driftGaussianUniformStep
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:49:31.410808+00:00
-- url     : https://prove2.me/submissions/6a92d6ea-2d54-4557-aa72-4c9964f2e55e

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (w d e : ℝ → ℝ) (hw : Measurable w) (C E b : ℝ) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (he : ∀ x, |e x| ≤ E)
    (h1 : Integrable (fun z : ℝ => z) μ) (hc : ∫ z, z ∂μ = 0)
    (h2 : Integrable (fun z : ℝ => z^2) μ) (h3 : Integrable (fun z : ℝ => |z|^3) μ)
    (hT : ∀ x y, |w (x+y)-w x-d x*y-e x/2*y^2| ≤ C*|y|^3)
    (t : ℝ) (ht : 0 ≤ t) (x : ℝ) :
    |(∫ z, w (x+(b*t+Real.sqrt t*z)) ∂μ)-w x-
      t*(b*d x+e x/2*(∫ z, z^2 ∂μ))| ≤
      E/2*(b*t)^2 + 4*C*(|b*t|^3+(Real.sqrt t)^3*(∫ z, |z|^3 ∂μ)) := by
  let s := Real.sqrt t
  let y (z : ℝ) := b*t+s*z
  let R (z : ℝ) := w (x+y z)-w x-d x*y z-e x/2*(y z)^2
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : s^2=t := Real.sq_sqrt ht
  have hm : Measurable y := measurable_const.add (measurable_const.mul measurable_id)
  have hy : Integrable y μ := (integrable_const _).add (h1.const_mul s)
  have hy2' (z : ℝ) : (y z)^2 = (b*t)^2+(2*(b*t)*s)*z+s^2*z^2 := by dsimp [y]; ring
  have hy2 : Integrable (fun z => (y z)^2) μ :=
    ((integrable_const _).add (h1.const_mul (2*(b*t)*s)) |>.add (h2.const_mul (s^2))).congr
      (Eventually.of_forall (fun z => (hy2' z).symm))
  let G (z : ℝ) := (4*C)*(|b*t|^3+s^3*|z|^3)
  have hGi : Integrable G μ := ((integrable_const _).add (h3.const_mul (s^3))).const_mul (4*C)
  have hB (z : ℝ) : ‖R z‖ ≤ G z := by
    have H (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : (u+v)^3 ≤ 4*(u^3+v^3) := by
      have hh := mul_nonneg (add_nonneg hu hv) (sq_nonneg (u-v))
      nlinarith only [hh]
    have hy' : |y z| ≤ |b*t|+s*|z| := by
      unfold y
      exact (abs_add_le ..).trans_eq (by rw [abs_mul s z,abs_of_nonneg hs])
    rw [Real.norm_eq_abs]
    have J := (pow_le_pow_left₀ (abs_nonneg _) hy' 3).trans
      (H |b*t| (s*|z|) (abs_nonneg _) (mul_nonneg hs (abs_nonneg _)))
    rw [mul_pow] at J
    exact (hT x (y z)).trans ((mul_le_mul_of_nonneg_left J hC).trans_eq (by unfold G; ring))
  have hR : Integrable R μ :=
    hGi.mono' ((((hw.comp (measurable_const.add hm)).sub measurable_const).sub
      (measurable_const.mul hm)).sub (measurable_const.mul (hm.pow_const 2))).aestronglyMeasurable
      (Eventually.of_forall hB)
  have hW : Integrable (fun z => w (x+y z)) μ :=
    (((hR.add (integrable_const (w x))).add (hy.const_mul (d x))).add (hy2.const_mul (e x/2))).congr
      (Eventually.of_forall (fun z => by
        change R z+w x+d x*y z+e x/2*(y z)^2=w (x+y z)
        unfold R; ring))
  have hyE : (∫ z, y z ∂μ)=b*t := by
    have H := integral_add (f := fun _ : ℝ => b*t) (g := fun z : ℝ => s*z)
      (integrable_const _) (h1.const_mul s)
    change (∫ z, y z ∂μ) = (∫ _ : ℝ, b*t ∂μ) + ∫ z : ℝ, s*z ∂μ at H
    rw [H,integral_const_mul s,hc,mul_zero,add_zero,integral_const,probReal_univ,one_smul]
  have hyV : (∫ z, (y z)^2 ∂μ)=(b*t)^2+t*(∫ z, z^2 ∂μ) := by
    simp_rw [hy2']
    have A := integral_add (f := fun z : ℝ => (b*t)^2+(2*(b*t)*s)*z)
      (g := fun z : ℝ => s^2*z^2) ((integrable_const _).add (h1.const_mul _)) (h2.const_mul _)
    have B := integral_add (f := fun _ : ℝ => (b*t)^2)
      (g := fun z : ℝ => (2*(b*t)*s)*z) (integrable_const _) (h1.const_mul _)
    change (∫ z, (b*t)^2+(2*(b*t)*s)*z+s^2*z^2 ∂μ) =
      (∫ z, (b*t)^2+(2*(b*t)*s)*z ∂μ)+∫ z, s^2*z^2 ∂μ at A
    change (∫ z, (b*t)^2+(2*(b*t)*s)*z ∂μ) =
      (∫ _ : ℝ, (b*t)^2 ∂μ)+∫ z : ℝ, (2*(b*t)*s)*z ∂μ at B
    rw [A,B,integral_const,probReal_univ,one_smul,integral_const_mul (2*(b*t)*s),
      integral_const_mul (s^2),hc,mul_zero,add_zero,hs₂]
  have hRE : (∫ z, R z ∂μ) = (∫ z, w (x+y z) ∂μ)-w x-
      t*(b*d x+e x/2*(∫ z, z^2 ∂μ))-e x/2*(b*t)^2 := by
    let A (z : ℝ) := w (x+y z)
    let B (z : ℝ) := d x*y z
    let D (z : ℝ) := e x/2*(y z)^2
    have hF : R = A-(fun _ : ℝ => w x)-B-D := rfl
    have hAI : Integrable A μ := hW
    have hBI : Integrable B μ := hy.const_mul (d x)
    have hDI : Integrable D μ := hy2.const_mul (e x/2)
    have H₁ := integral_sub (f := A-(fun _ : ℝ => w x)-B) (g := D)
        ((hAI.sub (integrable_const _)).sub hBI) hDI
    have H₂ := integral_sub (f := A-(fun _ : ℝ => w x)) (g := B)
      (hAI.sub (integrable_const _)) hBI
    have H₃ := integral_sub (f := A) (g := fun _ : ℝ => w x) hAI (integrable_const _)
    change (∫ z, (A-(fun _ : ℝ => w x)-B-D) z ∂μ) =
      (∫ z, (A-(fun _ : ℝ => w x)-B) z ∂μ)-∫ z, D z ∂μ at H₁
    change (∫ z, (A-(fun _ : ℝ => w x)-B) z ∂μ) =
      (∫ z, (A-(fun _ : ℝ => w x)) z ∂μ)-∫ z, B z ∂μ at H₂
    change (∫ z, (A-(fun _ : ℝ => w x)) z ∂μ) =
      (∫ z, A z ∂μ)-∫ _ : ℝ, w x ∂μ at H₃
    rw [hF,H₁,H₂,H₃,integral_const,probReal_univ,one_smul]
    change (∫ z, w (x+y z) ∂μ)-w x-(∫ z, d x*y z ∂μ)-(∫ z, (e x/2)*(y z)^2 ∂μ)=_
    rw [integral_const_mul (d x),integral_const_mul (e x/2),hyE,hyV]
    ring
  have hG : (∫ z, G z ∂μ) = 4*C*(|b*t|^3+s^3*(∫ z, |z|^3 ∂μ)) := by
    unfold G
    rw [integral_const_mul,integral_add (integrable_const _) (h3.const_mul _),
      integral_const,probReal_univ,one_smul,integral_const_mul]
  have HB := norm_integral_le_of_norm_le hGi (Eventually.of_forall hB)
  rw [Real.norm_eq_abs,hRE,hG] at HB
  let v : ℝ := (∫ z, w (x+y z) ∂μ)-w x-t*(b*d x+e x/2*(∫ z, z^2 ∂μ))
  let p : ℝ := e x/2*(b*t)^2
  have H := abs_add_le (v-p) p
  rw [sub_add_cancel] at H
  have hp : |p| ≤ E/2*(b*t)^2 := by
    unfold p
    rw [abs_mul (e x/2) ((b*t)^2),abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (sq_nonneg (b*t))]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (he x) (by norm_num)) (sq_nonneg _)
  change |v| ≤ _
  exact H.trans ((add_le_add HB hp).trans_eq (add_comm _ _))
