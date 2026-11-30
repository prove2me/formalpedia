-- Prove2me | solution 1 for Kyprianou.Ch06.dampedCharacteristicSineArctan
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:16:11.48395+00:00
-- url     : https://prove2.me/submissions/a8d147c8-3edb-421b-8592-5fe1b2064754

import Theorems.hex_78.hex_11.Thm_CohnElkies_integral_complexFrullaniKernel
import Theorems.hex_65.hex_9e.Thm_CohnElkies_complexFrullaniKernel_integrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open MeasureTheory Filter Set Complex
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hInt : IntegrableOn (fun t : ℝ => (charFun Q t).im / t) (Ioi 0))
    (r : ℝ) (hr : 0 < r) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * ((charFun Q t).im / t)) =
      ∫ x, Real.arctan (x / r) ∂Q := by
  let V := volume.restrict (Ioi (0 : ℝ))
  let f : ℝ → ℝ := fun t => (charFun Q t).im / t
  have him : ∀ t : ℝ, (charFun Q t).im = ∫ x, Real.sin (t * x) ∂Q := by
    intro t
    have hi : Integrable (fun x : ℝ => cexp (↑t * ↑x * I)) Q := by
      apply Integrable.of_bound (C := 1)
      · fun_prop
      · filter_upwards [] with x
        simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
    have hm := Complex.imCLM.integral_comp_comm hi
    change (∫ x, (cexp (↑t * ↑x * I)).im ∂Q) =
      (∫ x, cexp (↑t * ↑x * I) ∂Q).im at hm
    simp only [Complex.exp_im, Complex.mul_re, Complex.mul_im,
      ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero,
      add_zero, mul_one, Real.exp_zero, one_mul] at hm
    rw [charFun_apply_real, ← hm]
  have harg : ∀ (s x : ℝ), 0 < s → (Complex.log (↑s - ↑x * I)).im =
      -Real.arctan (x / s) := by
    intro s x hs
    let z : ℂ := ↑s - ↑x * I
    have hz : z.re = s := by simp [z, Complex.mul_re]
    have hzi : z.im = -x := by simp [z, Complex.mul_im]
    rw [Complex.log_im]
    change z.arg = _
    rw [← Real.arctan_tan
      (Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl (hz ▸ hs)))
      (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (hz ▸ hs))),
      Complex.tan_arg,hz,hzi,neg_div,Real.arctan_neg]
  have hreg : ∀ R : ℝ, 0 < R →
      (∫ t in Ioi (0 : ℝ), (Real.exp (-r * t) - Real.exp (-R * t)) * f t) =
        ∫ x, Real.arctan (x / r) - Real.arctan (x / R) ∂Q := by
    intro R hR
    let k : ℝ → ℝ := fun t => (Real.exp (-r * t) - Real.exp (-R * t)) / t
    let H : ℝ × ℝ → ℝ := fun p => k p.1 * Real.sin (p.1 * p.2)
    have hc := CohnElkies.complexFrullaniKernel_integrable
      (z := (r : ℂ)) (w := (R : ℂ)) (by simpa) (by simpa)
    have hk : Integrable k V := by
      have hh := Complex.reCLM.integrable_comp hc
      apply hh.congr
      filter_upwards [] with t
      change (CohnElkies.complexFrullaniKernel (↑r) (↑R) t).re = k t
      simp [CohnElkies.complexFrullaniKernel,k, Complex.div_ofReal_re,
        ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.exp_ofReal_re]
    have hkm : Measurable k := by dsimp [k]; fun_prop
    have hHm : Measurable H := by dsimp [H]; fun_prop
    have hdom : Integrable (fun p : ℝ × ℝ => k p.1) (V.prod Q) := by
      apply (integrable_prod_iff (hkm.comp measurable_fst).aestronglyMeasurable).mpr
      constructor
      · exact Eventually.of_forall (fun t => integrable_const (k t))
      · simpa using hk.norm
    have hH : Integrable H (V.prod Q) := by
      apply hdom.mono hHm.aestronglyMeasurable
      filter_upwards [] with p
      dsimp [H]
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    have hkernel : ∀ x : ℝ, (∫ t, k t * Real.sin (t * x) ∂V) =
        Real.arctan (x / r) - Real.arctan (x / R) := by
      intro x
      let z : ℂ := ↑r - ↑x * I
      let w : ℂ := ↑R - ↑x * I
      have hz : 0 < z.re := by simpa [z, Complex.mul_re] using hr
      have hw : 0 < w.re := by simpa [w, Complex.mul_re] using hR
      have hi := CohnElkies.complexFrullaniKernel_integrable hz hw
      have he := Complex.imCLM.integral_comp_comm hi
      change (∫ t, (CohnElkies.complexFrullaniKernel z w t).im ∂V) =
        (∫ t, CohnElkies.complexFrullaniKernel z w t ∂V).im at he
      rw [CohnElkies.integral_complexFrullaniKernel hz hw, Complex.sub_im] at he
      change _ = (Complex.log (↑R - ↑x * I)).im -
        (Complex.log (↑r - ↑x * I)).im at he
      rw [harg R x hR, harg r x hr] at he
      rw [← show -Real.arctan (x / R) - -Real.arctan (x / r) =
        Real.arctan (x / r) - Real.arctan (x / R) by ring] 
      rw [← he]
      apply integral_congr_ae
      filter_upwards [] with t
      dsimp [CohnElkies.complexFrullaniKernel,z,w,k]
      simp only [Complex.div_ofReal_im,Complex.sub_im,Complex.exp_im,Complex.mul_re,
        Complex.mul_im,Complex.neg_re,Complex.neg_im,ofReal_re,ofReal_im,
        I_re,I_im,mul_zero,sub_zero,add_zero,mul_one]
      simp only [Complex.sub_re, Complex.mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_sub, neg_neg, zero_add]
      rw [mul_comm x t]
      ring
    change (∫ t, (Real.exp (-r * t) - Real.exp (-R * t)) * f t ∂V) = _
    calc
      _ = ∫ t, ∫ x, k t * Real.sin (t * x) ∂Q ∂V := by
        apply integral_congr_ae
        filter_upwards [] with t
        rw [integral_const_mul, ← him]
        dsimp [k,f]
        ring
      _ = ∫ x, ∫ t, k t * Real.sin (t * x) ∂V ∂Q :=
        integral_integral_swap hH
      _ = _ := integral_congr_ae (Eventually.of_forall hkernel)
  have hl : Tendsto (fun R : ℝ => ∫ t in Ioi (0 : ℝ),
      (Real.exp (-r * t) - Real.exp (-R * t)) * f t) atTop
      (nhds (∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * f t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖)
    · exact Eventually.of_forall (fun R => by
        apply AEStronglyMeasurable.mul _ hInt.aestronglyMeasurable
        fun_prop)
    · filter_upwards [eventually_ge_atTop r] with R hR
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h1 : Real.exp (-R * t) ≤ Real.exp (-r * t) :=
        Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hR) ht.le])
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h1)]
      apply mul_le_of_le_one_left (norm_nonneg _)
      have h2 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hr.le ht.le] :
        -r * t ≤ 0)
      linarith [Real.exp_pos (-R * t)]
    · exact hInt.norm
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hd : Tendsto (fun R : ℝ => Real.exp (-R * t)) atTop (nhds 0) := by
        apply Real.tendsto_exp_atBot.comp
        have h := (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop).const_mul_atTop_of_neg (neg_lt_zero.mpr (show 0 < t from ht))
        convert h using 1
        ext R
        simp only [id_eq]
        ring
      simpa using (tendsto_const_nhds.sub hd).mul_const (f t)
  have hright : Tendsto (fun R : ℝ => ∫ x, Real.arctan (x / r) -
      Real.arctan (x / R) ∂Q) atTop (nhds (∫ x, Real.arctan (x / r) ∂Q)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => Real.pi)
    · exact Eventually.of_forall (fun R => by fun_prop)
    · exact Eventually.of_forall (fun R => Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [(Real.arctan_mem_Ioo (x/r)).1,
          (Real.arctan_mem_Ioo (x/r)).2,(Real.arctan_mem_Ioo (x/R)).1,
          (Real.arctan_mem_Ioo (x/R)).2]))
    · exact integrable_const _
    · filter_upwards [] with x
      have ht : Tendsto (fun R : ℝ => x / R) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul x
      have ha := Real.continuous_arctan.continuousAt.tendsto.comp ht
      simpa using (tendsto_const_nhds.sub ha)
  have he : (fun R : ℝ => ∫ t in Ioi (0 : ℝ),
      (Real.exp (-r * t) - Real.exp (-R * t)) * f t) =ᶠ[atTop]
      (fun R : ℝ => ∫ x, Real.arctan (x / r) - Real.arctan (x / R) ∂Q) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact hreg R hR
  exact tendsto_nhds_unique (hl.congr' he) hright
