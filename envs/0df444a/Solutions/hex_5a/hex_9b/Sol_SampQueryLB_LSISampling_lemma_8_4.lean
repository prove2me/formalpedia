-- Prove2me | solution 1 for SampQueryLB.LSISampling.lemma_8_4
-- status  : ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-11-30T07:13:30.935783+00:00
-- url     : https://prove2.me/submissions/09730db1-f1c5-463e-b43d-fdd310935539

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_1a.hex_c0.Def_SampQueryLB_LSISampling_Inequalities
import Definitions.hex_e9.hex_c2.Def_SampQueryLB_LSISampling_HiddenCap
import Theorems.hex_09.hex_3c.Thm_SampQueryLB_LSISampling_lemma_8_2
import Theorems.hex_62.hex_14.Thm_SampQueryLB_LSISampling_basic_properties

/-!
# Lemma 8.4 — regularity and the known minimizer

Zhou, Suzuki, *Towards the Query Complexity of Sampling under Strong Log-Concavity and
Log-Sobolev Inequalities*, arXiv:2611.05813, §8.1, Lemma 8.4.

Write `b(x) = χ(‖x‖/√d) h_t(s_u(x))` for the perturbation, so that `V_u = B - b` with
`B(x) = ¾‖x‖²`, and put `R = √d`, `r = ‖x‖`. The proof uses Lemma 8.2 (`h_t` is smooth and even,
`0 ≤ h_t ≤ 4t²`, `|h_t'| ≤ 2t`, `|h_t''| ≤ C t²`) and, from the basic properties (85), the
smoothness of `V_u` and `π_u = gibbs V_u`.

* Evenness: `s_u(-x) = -s_u(x)` and `h_t` is even. `V_u(0) = 0` because `χ(0) = 0`.
* Lower bound: where `χ(r/R) ≠ 0` one has `r² > d/4 ≥ 16t²`, so `b ≤ 4t² ≤ r²/4` and
  `V_u ≥ r²/2`; elsewhere `V_u = ¾r²`. Hence the origin is the unique minimizer.
* Mean zero: `‖x‖ e^{-V_u(x)} ≤ e^{-‖x‖²/4}` gives the first moment, and the integrand
  `x e^{-V_u(x)}` is odd.
* Hessian: the first- and second-order chain and product rules are used as norm bounds
  (`C2Bound`) and applied to `‖x‖ = √(‖x‖²)`, `1/‖x‖`, `σ = ⟨u, x⟩/‖x‖`, `s_u = Rσ`, `h_t ∘ s_u`,
  `χ(‖x‖/R)` and the product `b`. Outside the shell `χ, χ', χ''` vanish at `r/R`; inside,
  `R/r < 2` and `1/r < 2`. Finally `∇V_u` is the image of `DV_u` under the Riesz isometry.
-/

open MeasureTheory ProbabilityTheory OAI.LogConcaveSampling SampQueryLB.WarmSLC
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace SampQueryLB.LSISampling.HiddenCapRegularity

/-! ## Second-order calculus: norm bounds for first and second derivatives -/

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem eventually_differentiableAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (h : ContDiffAt ℝ 2 f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  (h.eventually (by simp)).mono fun _ hy => hy.differentiableAt two_ne_zero

theorem differentiableAt_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (h : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (fderiv ℝ f) x :=
  (h.fderiv_right (m := 1) one_add_one_eq_two.le).differentiableAt one_ne_zero

theorem differentiableAt_deriv {g : ℝ → ℝ} {z : ℝ} (h : ContDiffAt ℝ 2 g z) :
    DifferentiableAt ℝ (deriv g) z := by
  have h1 : DifferentiableAt ℝ (fun y => fderiv ℝ g y 1) z :=
    (differentiableAt_fderiv h).clm_apply (differentiableAt_const 1)
  exact h1

/-- Chain rule for a scalar function of a scalar field. -/
theorem fderiv_scomp {g : ℝ → ℝ} {φ : E → ℝ} {x : E} (hg : DifferentiableAt ℝ g (φ x))
    (hφ : DifferentiableAt ℝ φ x) :
    fderiv ℝ (fun y => g (φ y)) x = deriv g (φ x) • fderiv ℝ φ x :=
  (hg.hasDerivAt.comp_hasFDerivAt x hφ.hasFDerivAt).fderiv

section Generic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Norm bound for the derivative of `c • G`. -/
theorem norm_fderiv_smul_le {c : E → ℝ} {G : E → F} {x : E} (hc : DifferentiableAt ℝ c x)
    (hG : DifferentiableAt ℝ G x) :
    ‖fderiv ℝ (fun y => c y • G y) x‖ ≤ |c x| * ‖fderiv ℝ G x‖ + ‖fderiv ℝ c x‖ * ‖G x‖ := by
  rw [fderiv_fun_smul hc hG]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs]

theorem norm_fderiv_add_le {f g : E → F} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    ‖fderiv ℝ (fun y => f y + g y) x‖ ≤ ‖fderiv ℝ f x‖ + ‖fderiv ℝ g x‖ := by
  rw [fderiv_fun_add hf hg]
  exact norm_add_le _ _

theorem norm_fderiv_sub_le {f g : E → F} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    ‖fderiv ℝ (fun y => f y - g y) x‖ ≤ ‖fderiv ℝ f x‖ + ‖fderiv ℝ g x‖ := by
  rw [fderiv_fun_sub hf hg]
  exact norm_sub_le _ _

theorem norm_fderiv_const_le (v : F) (x : E) : ‖fderiv ℝ (fun _ : E => v) x‖ ≤ 0 := by
  simp

end Generic

/-- Second-order chain rule, as a norm bound:
`‖D²(g ∘ φ)‖ ≤ |g''| ‖Dφ‖² + |g'| ‖D²φ‖`. -/
theorem norm_fderiv_fderiv_scomp_le {g : ℝ → ℝ} {φ : E → ℝ} {x : E}
    (hg : ContDiffAt ℝ 2 g (φ x)) (hφ : ContDiffAt ℝ 2 φ x) :
    ‖fderiv ℝ (fderiv ℝ (fun y => g (φ y))) x‖ ≤
      |deriv (deriv g) (φ x)| * ‖fderiv ℝ φ x‖ ^ 2 +
        |deriv g (φ x)| * ‖fderiv ℝ (fderiv ℝ φ) x‖ := by
  have hφ1 : DifferentiableAt ℝ φ x := hφ.differentiableAt two_ne_zero
  have hφd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ y := eventually_differentiableAt hφ
  have hgd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g (φ y) :=
    hφ.continuousAt.eventually (eventually_differentiableAt hg)
  have heq : fderiv ℝ (fun y => g (φ y)) =ᶠ[𝓝 x] fun y => deriv g (φ y) • fderiv ℝ φ y := by
    filter_upwards [hφd, hgd] with y hy1 hy2 using fderiv_scomp hy2 hy1
  have hD1 : DifferentiableAt ℝ (fderiv ℝ φ) x := differentiableAt_fderiv hφ
  have hD2 : DifferentiableAt ℝ (deriv g) (φ x) := differentiableAt_deriv hg
  have hD3 : DifferentiableAt ℝ (fun y => deriv g (φ y)) x := hD2.comp x hφ1
  have key := norm_fderiv_smul_le hD3 hD1
  rw [fderiv_scomp hD2 hφ1, norm_smul, Real.norm_eq_abs] at key
  rw [heq.fderiv_eq]
  refine key.trans (le_of_eq ?_)
  ring

/-- Product rule, as a norm bound. -/
theorem norm_fderiv_mul_le {a H : E → ℝ} {x : E} (ha : DifferentiableAt ℝ a x)
    (hH : DifferentiableAt ℝ H x) :
    ‖fderiv ℝ (fun y => a y * H y) x‖ ≤ |a x| * ‖fderiv ℝ H x‖ + |H x| * ‖fderiv ℝ a x‖ := by
  rw [fderiv_fun_mul ha hH]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

/-- Second-order product rule, as a norm bound:
`‖D²(aH)‖ ≤ |a| ‖D²H‖ + |H| ‖D²a‖ + 2 ‖Da‖ ‖DH‖`. -/
theorem norm_fderiv_fderiv_mul_le {a H : E → ℝ} {x : E} (ha : ContDiffAt ℝ 2 a x)
    (hH : ContDiffAt ℝ 2 H x) :
    ‖fderiv ℝ (fderiv ℝ (fun y => a y * H y)) x‖ ≤
      |a x| * ‖fderiv ℝ (fderiv ℝ H) x‖ + |H x| * ‖fderiv ℝ (fderiv ℝ a) x‖ +
        2 * ‖fderiv ℝ a x‖ * ‖fderiv ℝ H x‖ := by
  have ha1 : DifferentiableAt ℝ a x := ha.differentiableAt two_ne_zero
  have hH1 : DifferentiableAt ℝ H x := hH.differentiableAt two_ne_zero
  have ha2 : DifferentiableAt ℝ (fderiv ℝ a) x := differentiableAt_fderiv ha
  have hH2 : DifferentiableAt ℝ (fderiv ℝ H) x := differentiableAt_fderiv hH
  have heq : fderiv ℝ (fun y => a y * H y) =ᶠ[𝓝 x]
      fun y => a y • fderiv ℝ H y + H y • fderiv ℝ a y := by
    filter_upwards [eventually_differentiableAt ha, eventually_differentiableAt hH] with y hy1 hy2
      using fderiv_fun_mul hy1 hy2
  have h1 : DifferentiableAt ℝ (fun y => a y • fderiv ℝ H y) x := ha1.smul hH2
  have h2 : DifferentiableAt ℝ (fun y => H y • fderiv ℝ a y) x := hH1.smul ha2
  have k0 := norm_fderiv_add_le h1 h2
  have k1 := norm_fderiv_smul_le ha1 hH2
  have k2 := norm_fderiv_smul_le hH1 ha2
  rw [heq.fderiv_eq]
  refine k0.trans ((add_le_add k1 k2).trans (le_of_eq ?_))
  ring

/-- `f` is `C²` at `x`, its derivative at `x` has norm at most `A`, and its second derivative at
`x` has norm at most `B`. -/
structure C2Bound (f : E → ℝ) (x : E) (A B : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 f x
  d1 : ‖fderiv ℝ f x‖ ≤ A
  d2 : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B

namespace C2Bound

variable {f g a H φ : E → ℝ} {x : E} {A B A' B' A0 A1 A2 H0 H1 H2 G1 G2 : ℝ}

theorem mono (h : C2Bound f x A B) (hA : A ≤ A') (hB : B ≤ B') : C2Bound f x A' B' :=
  ⟨h.smooth, h.d1.trans hA, h.d2.trans hB⟩

theorem congr (h : C2Bound f x A B) (he : g =ᶠ[𝓝 x] f) : C2Bound g x A B :=
  ⟨h.smooth.congr_of_eventuallyEq he, by rw [he.fderiv_eq]; exact h.d1,
    by rw [he.fderiv.fderiv_eq]; exact h.d2⟩

theorem const (c : ℝ) (x : E) : C2Bound (fun _ : E => c) x 0 0 := by
  refine ⟨contDiffAt_const, by simp, ?_⟩
  have h0 : fderiv ℝ (fun _ : E => c) = fun _ : E => (0 : E →L[ℝ] ℝ) := by
    funext y
    simp
  rw [h0]
  exact norm_fderiv_const_le (0 : E →L[ℝ] ℝ) x

/-- Composition with a scalar function `g`. -/
theorem scomp (g : ℝ → ℝ) (hφ : C2Bound φ x A B) (hg : ContDiffAt ℝ 2 g (φ x))
    (h1 : |deriv g (φ x)| ≤ G1) (h2 : |deriv (deriv g) (φ x)| ≤ G2) :
    C2Bound (fun y => g (φ y)) x (G1 * A) (G2 * A ^ 2 + G1 * B) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans hφ.d1
  have hG1 : 0 ≤ G1 := (abs_nonneg _).trans h1
  have hG2 : 0 ≤ G2 := (abs_nonneg _).trans h2
  refine ⟨hg.comp x hφ.smooth, ?_, ?_⟩
  · rw [fderiv_scomp (hg.differentiableAt two_ne_zero) (hφ.smooth.differentiableAt two_ne_zero),
      norm_smul, Real.norm_eq_abs]
    exact mul_le_mul h1 hφ.d1 (norm_nonneg _) hG1
  · refine (norm_fderiv_fderiv_scomp_le hg hφ.smooth).trans ?_
    have hsq : ‖fderiv ℝ φ x‖ ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hφ.d1 2
    exact add_le_add (mul_le_mul h2 hsq (by positivity) hG2)
      (mul_le_mul h1 hφ.d2 (norm_nonneg (fderiv ℝ (fderiv ℝ φ) x)) hG1)

/-- Products. -/
theorem mul (ha : C2Bound a x A1 A2) (hH : C2Bound H x H1 H2) (ha0 : |a x| ≤ A0)
    (hH0 : |H x| ≤ H0) :
    C2Bound (fun y => a y * H y) x (A0 * H1 + H0 * A1) (A0 * H2 + H0 * A2 + 2 * A1 * H1) := by
  have hA0 : 0 ≤ A0 := (abs_nonneg _).trans ha0
  have hH0' : 0 ≤ H0 := (abs_nonneg _).trans hH0
  have hA1 : 0 ≤ A1 := (norm_nonneg _).trans ha.d1
  refine ⟨ha.smooth.mul hH.smooth, ?_, ?_⟩
  · refine (norm_fderiv_mul_le (ha.smooth.differentiableAt two_ne_zero)
      (hH.smooth.differentiableAt two_ne_zero)).trans ?_
    exact add_le_add (mul_le_mul ha0 hH.d1 (norm_nonneg _) hA0)
      (mul_le_mul hH0 ha.d1 (norm_nonneg _) hH0')
  · refine (norm_fderiv_fderiv_mul_le ha.smooth hH.smooth).trans ?_
    refine add_le_add (add_le_add
      (mul_le_mul ha0 hH.d2 (norm_nonneg (fderiv ℝ (fderiv ℝ H) x)) hA0)
      (mul_le_mul hH0 ha.d2 (norm_nonneg (fderiv ℝ (fderiv ℝ a) x)) hH0')) ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left ha.d1 zero_le_two) hH.d1 (norm_nonneg _)
      (by positivity)

/-- Constant multiples. -/
theorem const_mul (c : ℝ) (hH : C2Bound H x H1 H2) :
    C2Bound (fun y => c * H y) x (|c| * H1) (|c| * H2) :=
  ((const c x).mul hH le_rfl le_rfl).mono (by simp) (by simp)

/-- Differences. -/
theorem sub (hf : C2Bound f x A1 A2) (hg : C2Bound g x H1 H2) :
    C2Bound (fun y => f y - g y) x (A1 + H1) (A2 + H2) := by
  have hf1 : DifferentiableAt ℝ f x := hf.smooth.differentiableAt two_ne_zero
  have hg1 : DifferentiableAt ℝ g x := hg.smooth.differentiableAt two_ne_zero
  refine ⟨hf.smooth.sub hg.smooth, ?_, ?_⟩
  · rw [fderiv_fun_sub hf1 hg1]
    exact (norm_sub_le _ _).trans (add_le_add hf.d1 hg.d1)
  · have heq : fderiv ℝ (fun y => f y - g y) =ᶠ[𝓝 x] fun y => fderiv ℝ f y - fderiv ℝ g y := by
      filter_upwards [eventually_differentiableAt hf.smooth, eventually_differentiableAt hg.smooth]
        with y hy1 hy2 using fderiv_fun_sub hy1 hy2
    rw [heq.fderiv_eq]
    exact (norm_fderiv_sub_le (differentiableAt_fderiv hf.smooth)
      (differentiableAt_fderiv hg.smooth)).trans (add_le_add hf.d2 hg.d2)

end C2Bound

end Calculus

/-! ## One-variable derivatives of the square root and of the inverse -/

theorem deriv_sqrt_sq {r : ℝ} (hr : 0 < r) : deriv Real.sqrt (r ^ 2) = 1 / (2 * r) := by
  rw [(Real.hasDerivAt_sqrt (pow_pos hr 2).ne').deriv, Real.sqrt_sq hr.le]

theorem deriv_deriv_sqrt_sq {r : ℝ} (hr : 0 < r) :
    deriv (deriv Real.sqrt) (r ^ 2) = -(1 / (4 * r ^ 3)) := by
  have hy : (0 : ℝ) < r ^ 2 := pow_pos hr 2
  have heq : deriv Real.sqrt =ᶠ[𝓝 (r ^ 2)] fun z => (2 * Real.sqrt z)⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hy.ne'] with z hz
    rw [(Real.hasDerivAt_sqrt hz).deriv, one_div]
  have h1 : HasDerivAt (fun z => 2 * Real.sqrt z) (2 * (1 / (2 * Real.sqrt (r ^ 2)))) (r ^ 2) :=
    (Real.hasDerivAt_sqrt hy.ne').const_mul 2
  have hne : 2 * Real.sqrt (r ^ 2) ≠ 0 := by
    rw [Real.sqrt_sq hr.le]
    positivity
  have h2 : HasDerivAt (fun z => (2 * Real.sqrt z)⁻¹)
      (-(2 * (1 / (2 * Real.sqrt (r ^ 2)))) / (2 * Real.sqrt (r ^ 2)) ^ 2) (r ^ 2) :=
    h1.inv hne
  rw [heq.deriv_eq, h2.deriv, Real.sqrt_sq hr.le]
  field_simp
  ring

theorem deriv_deriv_inv {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv fun z : ℝ => z⁻¹) r = 2 / r ^ 3 := by
  have h1 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have h2 : HasDerivAt (fun z : ℝ => -(z ^ 2)⁻¹) (-(-(2 * r) / (r ^ 2) ^ 2)) r :=
    (h1.inv (pow_ne_zero 2 hr)).neg
  rw [deriv_inv', h2.deriv]
  field_simp

/-! ## The norm, the latitude and the cutoff -/

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem c2_normSq (x : E) : C2Bound (fun y : E => ‖y‖ ^ 2) x (2 * ‖x‖) 2 := by
  have hfd : fderiv ℝ (fun y : E => ‖y‖ ^ 2) = fun y => (2 : ℝ) • innerSL ℝ y := by
    funext y
    rw [fderiv_norm_sq_apply, two_nsmul, two_smul]
  refine ⟨(contDiff_norm_sq ℝ).contDiffAt, ?_, ?_⟩
  · rw [hfd, norm_smul, innerSL_apply_norm]
    simp
  · have hL : LipschitzWith 2 (fderiv ℝ (fun y : E => ‖y‖ ^ 2)) := by
      rw [hfd]
      refine LipschitzWith.of_dist_le_mul fun y z => ?_
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, ← map_sub, norm_smul, innerSL_apply_norm]
      simp
    exact (norm_fderiv_le_of_lipschitz ℝ hL).trans (le_of_eq (by simp))

theorem c2_norm {x : E} (hx : x ≠ 0) : C2Bound (fun y : E => ‖y‖) x 1 (2 / ‖x‖) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1 : |deriv Real.sqrt (‖x‖ ^ 2)| ≤ 1 / (2 * ‖x‖) := by
    rw [deriv_sqrt_sq hr, abs_of_pos (by positivity)]
  have h2 : |deriv (deriv Real.sqrt) (‖x‖ ^ 2)| ≤ 1 / (4 * ‖x‖ ^ 3) := by
    rw [deriv_deriv_sqrt_sq hr, abs_neg, abs_of_pos (by positivity)]
  have h := (c2_normSq x).scomp Real.sqrt (Real.contDiffAt_sqrt (pow_pos hr 2).ne') h1 h2
  have hfun : (fun y : E => Real.sqrt (‖y‖ ^ 2)) = fun y : E => ‖y‖ := by
    funext y
    exact Real.sqrt_sq (norm_nonneg y)
  rw [hfun] at h
  refine h.mono (le_of_eq ?_) (le_of_eq ?_)
  · field_simp
  · field_simp
    ring

theorem c2_normInv {x : E} (hx : x ≠ 0) :
    C2Bound (fun y : E => ‖y‖⁻¹) x (1 / ‖x‖ ^ 2) (4 / ‖x‖ ^ 3) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1 : |deriv (fun z : ℝ => z⁻¹) ‖x‖| ≤ 1 / ‖x‖ ^ 2 := by
    rw [deriv_inv, abs_neg, abs_of_pos (by positivity), one_div]
  have h2 : |deriv (deriv fun z : ℝ => z⁻¹) ‖x‖| ≤ 2 / ‖x‖ ^ 3 := by
    rw [deriv_deriv_inv hr.ne', abs_of_pos (by positivity)]
  have h := (c2_norm hx).scomp (fun z : ℝ => z⁻¹) (contDiffAt_inv ℝ hr.ne') h1 h2
  refine h.mono (le_of_eq (by ring)) (le_of_eq ?_)
  field_simp
  ring

theorem c2_inner (u x : E) : C2Bound (fun y : E => ⟪u, y⟫) x ‖u‖ 0 := by
  have hfd : fderiv ℝ (fun y : E => ⟪u, y⟫) = fun _ => innerSL ℝ u := by
    funext y
    exact (innerSL ℝ u).hasFDerivAt.fderiv
  refine ⟨(innerSL ℝ u).contDiff.contDiffAt, ?_, ?_⟩
  · rw [hfd, innerSL_apply_norm]
  · rw [hfd]
    exact norm_fderiv_const_le (innerSL ℝ u) x

/-- The latitude without its normalization: `σ(y) = ⟨u, y⟩ / ‖y‖`. -/
theorem c2_sigma {u x : E} (hu : ‖u‖ = 1) (hx : x ≠ 0) :
    C2Bound (fun y : E => ⟪u, y⟫ * ‖y‖⁻¹) x (2 / ‖x‖) (6 / ‖x‖ ^ 2) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h0 : |⟪u, x⟫| ≤ ‖x‖ := by
    have h := abs_real_inner_le_norm u x
    rwa [hu, one_mul] at h
  have hi : |‖x‖⁻¹| ≤ 1 / ‖x‖ := by
    rw [abs_of_pos (by positivity), one_div]
  have h := (c2_inner u x).mul (c2_normInv hx) h0 hi
  rw [hu] at h
  refine h.mono (le_of_eq ?_) (le_of_eq ?_)
  · field_simp
    ring
  · field_simp
    ring

theorem c2_lat {u x : E} (hu : ‖u‖ = 1) (hx : x ≠ 0) {R : ℝ} (hR : 0 ≤ R) :
    C2Bound (fun y : E => R * (⟪u, y⟫ * ‖y‖⁻¹)) x (R * (2 / ‖x‖)) (R * (6 / ‖x‖ ^ 2)) := by
  have h := (c2_sigma hu hx).const_mul R
  rwa [abs_of_nonneg hR] at h

theorem c2_comp_lat {u x : E} (hu : ‖u‖ = 1) (hx : x ≠ 0) {R : ℝ} (hR : 0 ≤ R) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) {G1 G2 : ℝ} (h1 : ∀ s, |deriv h s| ≤ G1)
    (h2 : ∀ s, |deriv (deriv h) s| ≤ G2) :
    C2Bound (fun y : E => h (R * (⟪u, y⟫ * ‖y‖⁻¹))) x (G1 * (R * (2 / ‖x‖)))
      (G2 * (R * (2 / ‖x‖)) ^ 2 + G1 * (R * (6 / ‖x‖ ^ 2))) :=
  (c2_lat hu hx hR).scomp h (hh.contDiffAt.of_le (by norm_cast)) (h1 _) (h2 _)

theorem c2_cutoff {x : E} (hx : x ≠ 0) {R : ℝ} (hR : 0 < R) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) :
    C2Bound (fun y : E => χ (‖y‖ / R)) x (|deriv χ (‖x‖ / R)| * R⁻¹)
      (|deriv (deriv χ) (‖x‖ / R)| * R⁻¹ ^ 2 + |deriv χ (‖x‖ / R)| * (R⁻¹ * (2 / ‖x‖))) := by
  have hRi : 0 < R⁻¹ := inv_pos.mpr hR
  have h : C2Bound (fun y : E => R⁻¹ * ‖y‖) x R⁻¹ (R⁻¹ * (2 / ‖x‖)) :=
    ((c2_norm hx).const_mul R⁻¹).mono (le_of_eq (by rw [abs_of_pos hRi, mul_one]))
      (le_of_eq (by rw [abs_of_pos hRi]))
  have hval : R⁻¹ * ‖x‖ = ‖x‖ / R := (div_eq_inv_mul _ _).symm
  have h' := h.scomp χ (hχ.contDiffAt.of_le (by norm_cast)) (le_refl |deriv χ (R⁻¹ * ‖x‖)|)
    (le_refl |deriv (deriv χ) (R⁻¹ * ‖x‖)|)
  rw [hval] at h'
  exact h'.congr (Filter.Eventually.of_forall fun y => by
    show χ (‖y‖ / R) = χ (R⁻¹ * ‖y‖)
    rw [div_eq_inv_mul])

/-- The perturbation `y ↦ χ(‖y‖/R) h(R ⟨u, y⟩/‖y‖)` away from the origin. -/
theorem c2_bump {u x : E} (hu : ‖u‖ = 1) (hx : x ≠ 0) {R : ℝ} (hR : 0 < R) {χ h : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hh : ContDiff ℝ ∞ h) {G0 G1 G2 : ℝ} (h0 : ∀ s, |h s| ≤ G0)
    (h1 : ∀ s, |deriv h s| ≤ G1) (h2 : ∀ s, |deriv (deriv h) s| ≤ G2) :
    ∃ A : ℝ, C2Bound (fun y : E => χ (‖y‖ / R) * h (R * (⟪u, y⟫ * ‖y‖⁻¹))) x A
      (|χ (‖x‖ / R)| * (G2 * (R * (2 / ‖x‖)) ^ 2 + G1 * (R * (6 / ‖x‖ ^ 2))) +
        G0 * (|deriv (deriv χ) (‖x‖ / R)| * R⁻¹ ^ 2 +
          |deriv χ (‖x‖ / R)| * (R⁻¹ * (2 / ‖x‖))) +
        2 * (|deriv χ (‖x‖ / R)| * R⁻¹) * (G1 * (R * (2 / ‖x‖)))) :=
  ⟨_, (c2_cutoff hx hR hχ).mul (c2_comp_lat hu hx hR.le hh h1 h2) le_rfl (h0 _)⟩

/-- The derivative of the gradient is the second derivative, up to the Riesz isometry. -/
theorem norm_fderiv_gradient_le [CompleteSpace E] (f : E → ℝ) (x : E) :
    ‖fderiv ℝ (gradient f) x‖ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  let T : StrongDual ℝ E ≃ₗᵢ[ℝ] E := (InnerProductSpace.toDual ℝ E).symm
  have hg : gradient f = T ∘ fderiv ℝ f := rfl
  rw [hg, T.comp_fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (fderiv ℝ (fderiv ℝ f) x))
    fun v => ?_
  show ‖T (fderiv ℝ (fderiv ℝ f) x v)‖ ≤ _
  rw [T.norm_map]
  exact (fderiv ℝ (fderiv ℝ f) x).le_opNorm v

end InnerProduct

/-! ## Arithmetic of the Hessian bound -/

theorem bump_arith {Ch M1 M2 t R r X0 X1 X2 : ℝ} (hCh : 0 ≤ Ch) (ht : 1 ≤ t) (hR : 1 ≤ R)
    (hr : R / 2 < r) (hX0' : X0 ≤ 1) (hX1 : 0 ≤ X1) (hX1' : X1 ≤ M1)
    (hX2 : 0 ≤ X2) (hX2' : X2 ≤ M2) :
    X0 * (Ch * t ^ 2 * (R * (2 / r)) ^ 2 + 2 * t * (R * (6 / r ^ 2))) +
        4 * t ^ 2 * (X2 * R⁻¹ ^ 2 + X1 * (R⁻¹ * (2 / r))) +
        2 * (X1 * R⁻¹) * (2 * t * (R * (2 / r))) ≤
      (16 * Ch + 48 + 4 * M2 + 32 * M1) * t ^ 2 := by
  have hR0 : 0 < R := by linarith
  have hr0 : 0 < r := by linarith
  have hrhalf : 1 / 2 ≤ r := by linarith
  have ht0 : 0 < t := by linarith
  have hM1 : 0 ≤ M1 := hX1.trans hX1'
  have hM2 : 0 ≤ M2 := hX2.trans hX2'
  -- the geometric quantities
  have hp0 : 0 ≤ R * (2 / r) := by positivity
  have hp4 : R * (2 / r) ≤ 4 := by
    rw [mul_div_assoc', div_le_iff₀ hr0]
    linarith
  have hq0 : 0 ≤ R * (6 / r ^ 2) := by positivity
  have hq24 : R * (6 / r ^ 2) ≤ 24 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul hrhalf (le_of_lt hr) (by positivity : (0 : ℝ) ≤ R / 2) hr0.le]
  have hw0 : 0 < R⁻¹ := inv_pos.mpr hR0
  have hw1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have hi4 : 2 / r ≤ 4 := by
    rw [div_le_iff₀ hr0]
    linarith
  have hi0 : 0 ≤ 2 / r := by positivity
  have he0 : 0 ≤ R⁻¹ * (2 / r) := by positivity
  have he4 : R⁻¹ * (2 / r) ≤ 4 := by
    calc R⁻¹ * (2 / r) ≤ 1 * 4 := mul_le_mul hw1 hi4 hi0 zero_le_one
      _ = 4 := one_mul 4
  have hwp : R⁻¹ * (R * (2 / r)) ≤ 4 := by
    rw [← mul_assoc, inv_mul_cancel₀ hR0.ne', one_mul]
    exact hi4
  -- the three terms
  have t1 : X0 * (Ch * t ^ 2 * (R * (2 / r)) ^ 2 + 2 * t * (R * (6 / r ^ 2))) ≤
      16 * Ch * t ^ 2 + 48 * t := by
    have hp2 : (R * (2 / r)) ^ 2 ≤ 16 := by nlinarith
    have a1 : Ch * t ^ 2 * (R * (2 / r)) ^ 2 ≤ Ch * t ^ 2 * 16 :=
      mul_le_mul_of_nonneg_left hp2 (by positivity)
    have a2 : 2 * t * (R * (6 / r ^ 2)) ≤ 2 * t * 24 :=
      mul_le_mul_of_nonneg_left hq24 (by positivity)
    have hin : 0 ≤ Ch * t ^ 2 * (R * (2 / r)) ^ 2 + 2 * t * (R * (6 / r ^ 2)) := by positivity
    calc X0 * (Ch * t ^ 2 * (R * (2 / r)) ^ 2 + 2 * t * (R * (6 / r ^ 2)))
        ≤ 1 * (Ch * t ^ 2 * (R * (2 / r)) ^ 2 + 2 * t * (R * (6 / r ^ 2))) :=
          mul_le_mul_of_nonneg_right hX0' hin
      _ ≤ 16 * Ch * t ^ 2 + 48 * t := by linarith
  have t2 : 4 * t ^ 2 * (X2 * R⁻¹ ^ 2 + X1 * (R⁻¹ * (2 / r))) ≤
      4 * M2 * t ^ 2 + 16 * M1 * t ^ 2 := by
    have hw2 : R⁻¹ ^ 2 ≤ 1 := by nlinarith
    have b1 : X2 * R⁻¹ ^ 2 ≤ M2 * 1 := mul_le_mul hX2' hw2 (by positivity) hM2
    have b2 : X1 * (R⁻¹ * (2 / r)) ≤ M1 * 4 := mul_le_mul hX1' he4 he0 hM1
    calc 4 * t ^ 2 * (X2 * R⁻¹ ^ 2 + X1 * (R⁻¹ * (2 / r)))
        ≤ 4 * t ^ 2 * (M2 * 1 + M1 * 4) :=
          mul_le_mul_of_nonneg_left (add_le_add b1 b2) (by positivity)
      _ = 4 * M2 * t ^ 2 + 16 * M1 * t ^ 2 := by ring
  have t3 : 2 * (X1 * R⁻¹) * (2 * t * (R * (2 / r))) ≤ 16 * M1 * t := by
    have c1 : X1 * (R⁻¹ * (R * (2 / r))) ≤ M1 * 4 :=
      mul_le_mul hX1' hwp (by positivity) hM1
    calc 2 * (X1 * R⁻¹) * (2 * t * (R * (2 / r)))
        = 4 * t * (X1 * (R⁻¹ * (R * (2 / r)))) := by ring
      _ ≤ 4 * t * (M1 * 4) := mul_le_mul_of_nonneg_left c1 (by positivity)
      _ = 16 * M1 * t := by ring
  have htt : t ≤ t ^ 2 := by nlinarith
  have hM1t : M1 * t ≤ M1 * t ^ 2 := mul_le_mul_of_nonneg_left htt hM1
  nlinarith [t1, t2, t3, htt, hM1t]


/-! ## The cutoff -/

section HiddenCap

variable {d : ℕ} {ϱ χ : ℝ → ℝ} {t : ℝ} {u : Point d}

theorem cutoff_eq_zero (hχ : IsRadialCutoff χ) {r : ℝ}
    (hr : r ∉ Set.Ioo (1 / 2 : ℝ) (6 / 5)) : χ r = 0 := by
  by_contra h
  exact hr (hχ.support (subset_tsupport χ h))

theorem deriv_cutoff_eq_zero (hχ : IsRadialCutoff χ) {r : ℝ}
    (hr : r ∉ Set.Ioo (1 / 2 : ℝ) (6 / 5)) : deriv χ r = 0 :=
  deriv_of_notMem_tsupport fun h => hr (hχ.support h)

theorem deriv_deriv_cutoff_eq_zero (hχ : IsRadialCutoff χ) {r : ℝ}
    (hr : r ∉ Set.Ioo (1 / 2 : ℝ) (6 / 5)) : deriv (deriv χ) r = 0 :=
  deriv_of_notMem_tsupport fun h => hr (hχ.support (tsupport_deriv_subset h))

theorem cutoff_hasCompactSupport (hχ : IsRadialCutoff χ) : HasCompactSupport χ :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport χ)
    (hχ.support.trans Set.Ioo_subset_Icc_self)

/-- The first two derivatives of the cutoff are bounded. -/
theorem cutoff_deriv_bounds (hχ : IsRadialCutoff χ) :
    ∃ M1 M2 : ℝ, (∀ r, |deriv χ r| ≤ M1) ∧ ∀ r, |deriv (deriv χ) r| ≤ M2 := by
  have hc := cutoff_hasCompactSupport hχ
  have hs1 : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχ.smooth).2
  obtain ⟨M1, hM1⟩ :=
    (hχ.smooth.continuous_deriv (by simp)).bounded_above_of_compact_support hc.deriv
  obtain ⟨M2, hM2⟩ :=
    (hs1.continuous_deriv (by simp)).bounded_above_of_compact_support hc.deriv.deriv
  exact ⟨M1, M2, fun r => by simpa [Real.norm_eq_abs] using hM1 r,
    fun r => by simpa [Real.norm_eq_abs] using hM2 r⟩

/-! ## Evenness, the value at the origin and the quadratic lower bound -/

theorem lat_neg (u x : Point d) : lat d u (-x) = -lat d u x := by
  unfold lat
  by_cases hx : x = 0
  · simp [hx]
  · rw [if_neg hx, if_neg (neg_ne_zero.mpr hx), inner_neg_right, norm_neg]
    ring

theorem capV_neg (heven : ∀ s, hinge ϱ t (-s) = hinge ϱ t s) (x : Point d) :
    capV ϱ χ d t u (-x) = capV ϱ χ d t u x := by
  unfold capV capBump baseB
  rw [norm_neg, lat_neg, heven]

theorem capV_zero (hχ : IsRadialCutoff χ) : capV ϱ χ d t u 0 = 0 := by
  have h0 : (0 : ℝ) ∉ Set.Ioo (1 / 2 : ℝ) (6 / 5) := fun h => by
    have h1 := h.1
    norm_num at h1
  unfold capV capBump baseB
  rw [norm_zero, zero_div, cutoff_eq_zero hχ h0]
  ring

theorem capV_lower (hχ : IsRadialCutoff χ)
    (hh : ∀ s, 0 ≤ hinge ϱ t s ∧ hinge ϱ t s ≤ 4 * t ^ 2) (hsd : 0 < Real.sqrt d)
    (hd : 64 * t ^ 2 ≤ (d : ℝ)) (x : Point d) : ‖x‖ ^ 2 / 2 ≤ capV ϱ χ d t u x := by
  unfold capV capBump baseB
  by_cases hc : ‖x‖ / Real.sqrt d ∈ Set.Ioo (1 / 2 : ℝ) (6 / 5)
  · have h1 : Real.sqrt d / 2 < ‖x‖ := by
      have h := hc.1
      rw [lt_div_iff₀ hsd] at h
      linarith
    have h2 : (d : ℝ) / 4 < ‖x‖ ^ 2 := by
      have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
      have hlt : (Real.sqrt d / 2) ^ 2 < ‖x‖ ^ 2 :=
        pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
      calc (d : ℝ) / 4 = (Real.sqrt d / 2) ^ 2 := by
            rw [div_pow, hsq]
            norm_num
        _ < ‖x‖ ^ 2 := hlt
    have hχr := hχ.range (‖x‖ / Real.sqrt d)
    have hhr := hh (lat d u x)
    have hb : χ (‖x‖ / Real.sqrt d) * hinge ϱ t (lat d u x) ≤ 1 * (4 * t ^ 2) :=
      mul_le_mul hχr.2 hhr.2 hhr.1 zero_le_one
    linarith
  · rw [cutoff_eq_zero hχ hc]
    nlinarith [sq_nonneg ‖x‖]

/-! ## The mean of an even Gibbs law with quadratic growth -/

theorem integrable_exp_neg_quarter (d : ℕ) :
    Integrable (fun x : Point d => Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Point d) (b := 1 / 4)
    (by norm_num)
  refine Integrable.of_integral_ne_zero ?_
  rw [h]
  positivity

/-- If `V` is continuous, even, and `V(x) ≥ ‖x‖²/2`, then the Gibbs law of `V` has a first
moment and mean zero. -/
theorem meanZero_gibbs {V : Point d → ℝ} (hV : Continuous V) (heven : ∀ x, V (-x) = V x)
    (hlow : ∀ x, ‖x‖ ^ 2 / 2 ≤ V x) : MeanZero (gibbs V) := by
  have hmeas : Measurable (gibbsDensity V) := by
    unfold gibbsDensity
    exact (Real.continuous_exp.comp hV.neg).measurable.ennreal_ofReal
  have hlt : ∀ᵐ x ∂(volume : Measure (Point d)), gibbsDensity V x < ⊤ :=
    Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top
  have htoReal : ∀ x, (gibbsDensity V x).toReal = Real.exp (-V x) := fun x =>
    ENNReal.toReal_ofReal (Real.exp_pos _).le
  -- the partition function does not vanish
  have hpart0 : partition V ≠ 0 := by
    unfold partition
    intro h
    rw [lintegral_eq_zero_iff hmeas] at h
    have hfalse : ∀ᵐ x ∂(volume : Measure (Point d)), False := by
      filter_upwards [h] with x hx
      have hpos : 0 < gibbsDensity V x := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
      exact hpos.ne' hx
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at hfalse
    exact NeZero.ne (volume : Measure (Point d)) hfalse
  -- `x e^{-V(x)}` is integrable: `‖x‖ e^{-V(x)} ≤ e^{-‖x‖²/4}`
  have hint : Integrable (fun x : Point d => Real.exp (-V x) • x) := by
    refine Integrable.mono' (integrable_exp_neg_quarter d) ?_
      (Filter.Eventually.of_forall fun x => ?_)
    · exact ((Real.continuous_exp.comp hV.neg).smul continuous_id).aestronglyMeasurable
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have h1 : ‖x‖ ≤ Real.exp (‖x‖ ^ 2 / 4) := by
        have h := Real.add_one_le_exp (‖x‖ ^ 2 / 4)
        nlinarith [sq_nonneg (‖x‖ / 2 - 1)]
      have h2 : Real.exp (-V x) ≤ Real.exp (-(‖x‖ ^ 2 / 2)) :=
        Real.exp_le_exp.mpr (by linarith [hlow x])
      calc Real.exp (-V x) * ‖x‖ ≤ Real.exp (-(‖x‖ ^ 2 / 2)) * Real.exp (‖x‖ ^ 2 / 4) :=
            mul_le_mul h2 h1 (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2) := by
            rw [← Real.exp_add]
            congr 1
            ring
  have hint1 : Integrable (fun x : Point d => x) (volume.withDensity (gibbsDensity V)) := by
    rw [integrable_withDensity_iff_integrable_smul' hmeas hlt]
    simpa only [htoReal] using hint
  refine ⟨?_, ?_⟩
  · unfold gibbs
    exact hint1.smul_measure (ENNReal.inv_ne_top.mpr hpart0)
  · unfold gibbs
    rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul hmeas hlt]
    have h0 : ∫ x : Point d, (gibbsDensity V x).toReal • x = 0 := by
      have h1 := integral_neg_eq_self (fun x : Point d => (gibbsDensity V x).toReal • x) volume
      have h2 : (fun x : Point d => (gibbsDensity V (-x)).toReal • -x) =
          fun x : Point d => -((gibbsDensity V x).toReal • x) := by
        funext x
        rw [htoReal, htoReal, heven, smul_neg]
      rw [h2, integral_neg] at h1
      have h3 : (2 : ℝ) • (∫ x : Point d, (gibbsDensity V x).toReal • x) = 0 := by
        calc (2 : ℝ) • (∫ x : Point d, (gibbsDensity V x).toReal • x)
            = (∫ x : Point d, (gibbsDensity V x).toReal • x) +
                ∫ x : Point d, (gibbsDensity V x).toReal • x := two_smul ℝ _
          _ = -(∫ x : Point d, (gibbsDensity V x).toReal • x) +
                ∫ x : Point d, (gibbsDensity V x).toReal • x := by rw [h1]
          _ = 0 := neg_add_cancel _
      exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
    rw [h0, smul_zero]

/-! ## The Hessian of the hidden-cap potential -/

theorem c2_baseB (x : Point d) : C2Bound (baseB d) x (3 / 4 * (2 * ‖x‖)) (3 / 2) := by
  have h := (c2_normSq x).const_mul (3 / 4)
  have habs : |(3 / 4 : ℝ)| = 3 / 4 := abs_of_pos (by norm_num)
  rw [habs] at h
  exact h.mono le_rfl (by norm_num)

/-- Near the origin the potential is the quadratic `B`. -/
theorem capV_eventuallyEq_zero (hχ : IsRadialCutoff χ) (hsd : 0 < Real.sqrt d) :
    capV ϱ χ d t u =ᶠ[𝓝 0] baseB d := by
  filter_upwards [Metric.ball_mem_nhds (0 : Point d) (half_pos hsd)] with y hy
  have hy' : ‖y‖ < Real.sqrt d / 2 := by simpa using hy
  have hc : ‖y‖ / Real.sqrt d ∉ Set.Ioo (1 / 2 : ℝ) (6 / 5) := by
    intro h
    have h1 := h.1
    rw [lt_div_iff₀ hsd] at h1
    linarith
  unfold capV capBump
  rw [cutoff_eq_zero hχ hc, zero_mul, sub_zero]

/-- Away from the origin the latitude is the smooth function `√d ⟨u, y⟩ / ‖y‖`. -/
theorem capV_eventuallyEq_of_ne {x : Point d} (hx : x ≠ 0) :
    capV ϱ χ d t u =ᶠ[𝓝 x] fun y =>
      baseB d y - χ (‖y‖ / Real.sqrt d) * hinge ϱ t (Real.sqrt d * (⟪u, y⟫ * ‖y‖⁻¹)) := by
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  have e : Real.sqrt d * ⟪u, y⟫ / ‖y‖ = Real.sqrt d * (⟪u, y⟫ * ‖y‖⁻¹) := by
    rw [div_eq_mul_inv, mul_assoc]
  unfold capV capBump lat
  rw [if_neg hy, e]

theorem capV_hessian (hχ : IsRadialCutoff χ) {Ch M1 M2 : ℝ} (hCh : 0 ≤ Ch)
    (hsm : ContDiff ℝ ∞ (hinge ϱ t))
    (hrange : ∀ s, 0 ≤ hinge ϱ t s ∧ hinge ϱ t s ≤ 4 * t ^ 2)
    (hd1 : ∀ s, |deriv (hinge ϱ t) s| ≤ 2 * t)
    (hd2 : ∀ s, |deriv (deriv (hinge ϱ t)) s| ≤ Ch * t ^ 2)
    (hM1 : ∀ r, |deriv χ r| ≤ M1) (hM2 : ∀ r, |deriv (deriv χ) r| ≤ M2) (ht : 4 ≤ t)
    (hd : 1 ≤ (d : ℝ)) (hu : ‖u‖ = 1) (x : Point d) :
    ‖fderiv ℝ (fderiv ℝ (capV ϱ χ d t u)) x‖ ≤ (16 * Ch + 50 + 4 * M2 + 32 * M1) * t ^ 2 := by
  have hR1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr hd
  have hR0 : 0 < Real.sqrt d := by linarith
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have hM1' : 0 ≤ M1 := (abs_nonneg _).trans (hM1 0)
  have hM2' : 0 ≤ M2 := (abs_nonneg _).trans (hM2 0)
  have hbase : (3 / 2 : ℝ) ≤ 2 * t ^ 2 := by nlinarith
  have hK0 : 0 ≤ (16 * Ch + 48 + 4 * M2 + 32 * M1) * t ^ 2 := by positivity
  by_cases hx : x = 0
  · subst hx
    have h := (c2_baseB (d := d) 0).congr (capV_eventuallyEq_zero (ϱ := ϱ) (t := t) (u := u) hχ hR0)
    refine h.d2.trans ?_
    linarith
  · obtain ⟨A, hA⟩ := c2_bump (E := Point d) hu hx hR0 hχ.smooth hsm (G0 := 4 * t ^ 2)
      (fun s => by
        rw [abs_of_nonneg (hrange s).1]
        exact (hrange s).2) hd1 hd2
    have h := ((c2_baseB x).sub hA).congr (capV_eventuallyEq_of_ne hx)
    refine h.d2.trans ?_
    by_cases hc : ‖x‖ / Real.sqrt d ∈ Set.Ioo (1 / 2 : ℝ) (6 / 5)
    · have hr : Real.sqrt d / 2 < ‖x‖ := by
        have h1 := hc.1
        rw [lt_div_iff₀ hR0] at h1
        linarith
      have hχr := hχ.range (‖x‖ / Real.sqrt d)
      have hX0 : |χ (‖x‖ / Real.sqrt d)| ≤ 1 := abs_le.mpr ⟨by linarith [hχr.1], hχr.2⟩
      have hb := bump_arith (Ch := Ch) (M1 := M1) (M2 := M2) (t := t) (R := Real.sqrt d)
        (r := ‖x‖) (X0 := |χ (‖x‖ / Real.sqrt d)|) (X1 := |deriv χ (‖x‖ / Real.sqrt d)|)
        (X2 := |deriv (deriv χ) (‖x‖ / Real.sqrt d)|) hCh ht1 hR1 hr hX0 (abs_nonneg _)
        (hM1 _) (abs_nonneg _) (hM2 _)
      linarith
    · rw [cutoff_eq_zero hχ hc, deriv_cutoff_eq_zero hχ hc, deriv_deriv_cutoff_eq_zero hχ hc]
      simp only [abs_zero, zero_mul, mul_zero, add_zero]
      linarith

end HiddenCap

end SampQueryLB.LSISampling.HiddenCapRegularity

open SampQueryLB.LSISampling SampQueryLB.LSISampling.HiddenCapRegularity

/-- **Lemma 8.4** (regularity and the known minimizer). -/
theorem solution (ϱ χ : ℝ → ℝ) (hϱ : IsMollifier ϱ) (hχ : IsRadialCutoff χ) :
    ∃ D : ℝ, 0 < D ∧ ∃ CL : ℝ, 0 < CL ∧ ∀ t : ℝ, 4 ≤ t → ∀ d : ℕ, D * t ^ 4 ≤ (d : ℝ) →
      ∀ u : Point d, ‖u‖ = 1 →
        (∀ x, capV ϱ χ d t u (-x) = capV ϱ χ d t u x) ∧
        capV ϱ χ d t u 0 = 0 ∧
        (∀ x, ‖x‖ ^ 2 / 2 ≤ capV ϱ χ d t u x) ∧
        (∀ x, x ≠ 0 → capV ϱ χ d t u 0 < capV ϱ χ d t u x) ∧
        MeanZero (capPi ϱ χ d t u) ∧
        ∀ x, ‖fderiv ℝ (gradient (capV ϱ χ d t u)) x‖ ≤ CL * t ^ 2 := by
  obtain ⟨Ch, hCh, hhinge⟩ := lemma_8_2 ϱ hϱ
  obtain ⟨Db, hDb, hbasic⟩ := basic_properties ϱ χ hϱ hχ
  obtain ⟨M1, M2, hM1, hM2⟩ := cutoff_deriv_bounds hχ
  have hM1' : 0 ≤ M1 := (abs_nonneg _).trans (hM1 0)
  have hM2' : 0 ≤ M2 := (abs_nonneg _).trans (hM2 0)
  refine ⟨Db + 4, by linarith, 16 * Ch + 50 + 4 * M2 + 32 * M1, by linarith, ?_⟩
  intro t ht d hd u hu
  obtain ⟨hsm, heven, hrange, -, -, -, -, hd1, hd2⟩ := hhinge t ht
  have ht2 : (16 : ℝ) ≤ t ^ 2 := by nlinarith
  have ht4 : t ^ 4 = t ^ 2 * t ^ 2 := by ring
  have ht4' : (0 : ℝ) ≤ t ^ 4 := by positivity
  have hDbd : Db * t ^ 4 ≤ (d : ℝ) := by nlinarith
  have h4d : 4 * t ^ 4 ≤ (d : ℝ) := by nlinarith [mul_nonneg hDb.le ht4']
  have hd64 : 64 * t ^ 2 ≤ (d : ℝ) := by nlinarith
  have hd1' : (1 : ℝ) ≤ d := by nlinarith
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨hVsm, -, hpi, -⟩ := hbasic t ht d hDbd u hu
  have hlow := capV_lower (u := u) hχ hrange hsd hd64
  have hzero : capV ϱ χ d t u 0 = 0 := capV_zero hχ
  refine ⟨capV_neg heven, hzero, hlow, ?_, ?_, ?_⟩
  · intro x hx
    rw [hzero]
    have h1 := hlow x
    have h2 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
    linarith
  · rw [hpi]
    exact meanZero_gibbs hVsm.continuous (capV_neg heven) hlow
  · intro x
    exact (norm_fderiv_gradient_le _ x).trans
      (capV_hessian hχ hCh.le hsm hrange hd1 hd2 hM1 hM2 ht hd1' hu x)
