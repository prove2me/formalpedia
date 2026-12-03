-- Prove2me | solution 1 for HessianDamping.DINSC.Z_deriv_le
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:27:38.55522+00:00
-- url     : https://prove2.me/submissions/af4dabfa-9b8e-4651-a8d0-45f10d8883da

import Definitions.hex_66.hex_43.Def_HessianDamping_DINSC_Setting
import Theorems.hex_19.hex_0d.Thm_HessianDamping_DINSC_strong_convexity_ineq
import Theorems.hex_1d.hex_a4.Thm_HessianDamping_DINSC_lyap_le_exp

set_option autoImplicit false
set_option maxHeartbeats 800000
open Set
open scoped InnerProductSpace
open HessianDamping.DINSC

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (hfconv : ConvexOn ℝ Set.univ f) (hfC2 : ContDiff ℝ 2 f)
    (μ : ℝ) (hμ : 0 < μ) (hsc : IsStronglyConvex f μ)
    (xstar : H) (hxstar : ∀ y, f xstar ≤ f y)
    (t₀ : ℝ) (ht₀ : 0 < t₀)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / (2 * Real.sqrt μ))
    (x xd xdd : ℝ → H) (hx : IsSolution19 f μ β t₀ x xd xdd) :
    ∀ t ∈ Ici t₀, ∃ Z' : ℝ, HasDerivWithinAt (Zfun f μ β xstar x) Z' (Ici t₀) t ∧
      Z' + Real.sqrt μ * Zfun f μ β xstar x t + β ^ 2 * ‖gradient f (x t)‖ ^ 2 ≤
        2 * lyap f μ β xstar x xd t₀ * Real.exp (Real.sqrt μ / 2 * t₀)
          * Real.exp (-(Real.sqrt μ / 2) * t) := by
  have hf : Differentiable ℝ f := hfC2.differentiable (by norm_num)
  intro t ht
  have hxt := (hx t ht).1
  let r : ℝ := Real.sqrt μ
  let z : H := x t - xstar
  let v : H := xd t
  let g : H := gradient f (x t)
  let F : ℝ := f (x t) - f xstar
  let E : ℝ := lyap f μ β xstar x xd t
  have hr : 0 ≤ r := Real.sqrt_nonneg μ
  have hfx : HasDerivWithinAt (fun u => f (x u) - f xstar)
      (inner ℝ g v) (Ici t₀) t := by
    simpa only [Function.comp_apply, inner_gradient_left, g, v] using
      ((hf (x t)).hasFDerivAt.comp_hasDerivWithinAt t hxt).sub_const (f xstar)
  have hZ : HasDerivWithinAt (Zfun f μ β xstar x)
      (2 * β * inner ℝ g v + 2 * r * inner ℝ z v) (Ici t₀) t := by
    convert! (hfx.const_mul (2 * β)).add
      ((hxt.sub_const xstar).norm_sq.const_mul r) using 1 <;> first | rfl | ring
  refine ⟨2 * β * inner ℝ g v + 2 * r * inner ℝ z v, hZ, ?_⟩
  have hF : 0 ≤ F := sub_nonneg.mpr (hxstar (x t))
  have hstrong : F + μ / 2 * ‖z‖ ^ 2 ≤ inner ℝ g z :=
    strong_convexity_ineq f hfconv hfC2 μ hμ hsc xstar hxstar (x t)
  have hinter : 0 ≤ inner ℝ z g - F := by
    rw [real_inner_comm g z]
    have hn : 0 ≤ μ / 2 * ‖z‖ ^ 2 := by positivity
    linarith [hstrong]
  have hprod := mul_nonneg (show 0 ≤ 2 * r * β by positivity) hinter
  have hrem : 0 ≤ 2 * F + ‖v‖ ^ 2 + 2 * r * β * (inner ℝ z g - F) := by
    nlinarith [hF, hprod, sq_nonneg ‖v‖]
  have halg :
      (2 * β * inner ℝ g v + 2 * r * inner ℝ z v) +
        r * Zfun f μ β xstar x t + β ^ 2 * ‖g‖ ^ 2 =
      2 * E - (2 * F + ‖v‖ ^ 2 + 2 * r * β * (inner ℝ z g - F)) := by
    change (2 * β * inner ℝ g v + 2 * r * inner ℝ z v) +
        r * (2 * β * F + r * ‖z‖ ^ 2) + β ^ 2 * ‖g‖ ^ 2 =
      2 * (F + 1 / 2 * ‖r • z + v + β • g‖ ^ 2) -
        (2 * F + ‖v‖ ^ 2 + 2 * r * β * (inner ℝ z g - F))
    simp only [norm_add_sq_real, inner_add_left,
      real_inner_smul_left, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm v g]
    ring
  have hdecay := lyap_le_exp f hfconv hfC2 μ hμ hsc xstar hxstar
    t₀ ht₀ β hβ0 hβ x xd xdd hx t ht
  change (2 * β * inner ℝ g v + 2 * r * inner ℝ z v) +
      r * Zfun f μ β xstar x t + β ^ 2 * ‖g‖ ^ 2 ≤
    2 * lyap f μ β xstar x xd t₀ * Real.exp (r / 2 * t₀) * Real.exp (-(r / 2) * t)
  calc
    _ ≤ 2 * E := by rw [halg]; linarith [hrem]
    _ ≤ 2 * lyap f μ β xstar x xd t₀ * Real.exp (-(r / 2) * (t - t₀)) := by
      dsimp only [E, r]
      linarith [hdecay]
    _ = 2 * lyap f μ β xstar x xd t₀ * Real.exp (r / 2 * t₀) *
        Real.exp (-(r / 2) * t) := by
      have he : Real.exp (-(r / 2) * (t - t₀)) =
          Real.exp (r / 2 * t₀) * Real.exp (-(r / 2) * t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he]
      ring
