-- Prove2me | solution 1 for FiniteEnergyPlane.eq_of_differentiableOn_upperHalfPlane_of_im_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T17:57:42.575305+00:00
-- url     : https://prove2.me/submissions/39513781-73fd-4f44-b834-007b4e71f50f

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib

open Set Metric Filter Topology Complex

set_option linter.all false
set_option autoImplicit false


namespace FiniteEnergyPlane.BPHL

theorem norm_le_on_closed (h : ℂ → ℂ) (hc : ContinuousOn h {z | 0 ≤ z.im}) (C : ℝ)
    (hb : ∀ z : ℂ, 0 < z.im → ‖h z‖ ≤ C) : ∀ z : ℂ, 0 ≤ z.im → ‖h z‖ ≤ C := by
  intro z hz
  have hz' : z ∈ closure {z : ℂ | 0 < z.im} := by rw [closure_setOfPred_lt_im]; exact hz
  refine le_on_closure (s := {z : ℂ | 0 < z.im}) (f := fun z => ‖h z‖) (g := fun _ => C) (fun z hz => hb z hz) ?_
    continuousOn_const hz'
  rw [closure_setOfPred_lt_im]; exact hc.norm

theorem main (h : ℂ → ℂ)
    (hd : DifferentiableOn ℂ h {z | 0 < z.im}) (hc : ContinuousOn h {z | 0 ≤ z.im}) (C : ℝ)
    (hb : ∀ z : ℂ, 0 < z.im → ‖h z‖ ≤ C) (hreal : ∀ x : ℝ, (h x).im = 0) :
    ∀ z₁ z₂ : ℂ, 0 ≤ z₁.im → 0 ≤ z₂.im → h z₁ = h z₂ := by
  have im_nonneg : ∀ h : ℂ → ℂ, DifferentiableOn ℂ h {z | 0 < z.im} →
      ContinuousOn h {z | 0 ≤ z.im} → (∀ z : ℂ, 0 < z.im → ‖h z‖ ≤ C) →
      (∀ x : ℝ, (h x).im = 0) → ∀ z : ℂ, 0 ≤ z.im → 0 ≤ (h z).im := by
    intro h hd hc hb hreal
    have hK := norm_le_on_closed h hc C hb
    set f : ℂ → ℂ := fun ζ => Complex.exp (Complex.I * h (Complex.I * ζ)) with hf
    have him : ∀ ζ : ℂ, (Complex.I * ζ).im = ζ.re := by intro ζ; simp
    have hnf : ∀ ζ, ‖f ζ‖ = Real.exp (-(h (Complex.I * ζ)).im) := by
      intro ζ; simp [hf, Complex.norm_exp]
    have hfb : ∀ ζ : ℂ, 0 ≤ ζ.re → ‖f ζ‖ ≤ Real.exp C := by
      intro ζ hζ; rw [hnf]; apply Real.exp_le_exp.2
      have h1 := hK _ (by rw [him]; exact hζ)
      have h2 := Complex.abs_im_le_norm (h (Complex.I * ζ))
      have h3 := neg_abs_le (h (Complex.I * ζ)).im
      linarith
    have hUo : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hdc : DiffContOnCl ℂ f {z | 0 < z.re} := by
      constructor
      · intro ζ hζ
        have hm : Complex.I * ζ ∈ {z : ℂ | 0 < z.im} := by
          simp only [mem_setOf_eq, him]; exact hζ
        have h1 : DifferentiableAt ℂ h (Complex.I * ζ) :=
          (hd _ hm).differentiableAt (hUo.mem_nhds hm)
        have h2 : DifferentiableAt ℂ (fun ζ => Complex.I * ζ) ζ :=
          (differentiableAt_id).const_mul Complex.I
        exact ((h1.comp ζ h2).const_mul Complex.I).cexp.differentiableWithinAt
      · rw [closure_setOfPred_lt_re]
        have : ContinuousOn (fun ζ => h (Complex.I * ζ)) {z : ℂ | 0 ≤ z.re} :=
          hc.comp (continuous_const.mul continuous_id).continuousOn
            (fun ζ hζ => by simp only [mem_setOf_eq, him]; exact hζ)
        exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul this)
    have hexp : ∃ c < (2 : ℝ), ∃ B,
        f =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | 0 < z.re}] fun z => Real.exp (B * ‖z‖ ^ c) := by
      refine ⟨0, by norm_num, 0, ?_⟩
      refine Asymptotics.IsBigO.of_bound (Real.exp C) ?_
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with ζ hζ
      simp only [zero_mul, Real.exp_zero, norm_one, mul_one]
      exact hfb ζ (le_of_lt hζ)
    have hre : IsBoundedUnder (· ≤ ·) atTop fun x : ℝ => ‖f x‖ := by
      refine Filter.isBoundedUnder_of_eventually_le (a := Real.exp C) ?_
      filter_upwards [eventually_ge_atTop 0] with x hx
      exact hfb x (by simpa using hx)
    have himag : ∀ x : ℝ, ‖f (x * Complex.I)‖ ≤ 1 := by
      intro x
      rw [hnf]
      have : Complex.I * (↑x * Complex.I) = ((-x : ℝ) : ℂ) := by
        push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [this, hreal]; simp
    intro z hz
    have hPL := PhragmenLindelof.right_half_plane_of_bounded_on_real hdc hexp hre himag
      (z := -Complex.I * z) (by simp; exact hz)
    rw [hnf] at hPL
    have : Complex.I * (-Complex.I * z) = z := by ring_nf; rw [Complex.I_sq]; ring
    rw [this] at hPL
    have := Real.exp_le_one_iff.1 hPL
    linarith
  have h1 := im_nonneg h hd hc hb hreal
  have h2 := im_nonneg (fun z => -h z) hd.neg hc.neg (by simpa using hb) (by simpa using hreal)
  have hre : ∀ z : ℂ, 0 ≤ z.im → (h z).im = 0 := by
      intro z hz
      have a1 := h1 z hz; have a2 := h2 z hz
      simp only [Complex.neg_im] at a2
      linarith
  set U := {z : ℂ | 0 < z.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have han : AnalyticOnNhd ℂ h U := hd.analyticOnNhd hUo
  rcases han.is_constant_or_isOpen (convex_halfSpace_im_gt 0).isPreconnected with ⟨c, hc'⟩ | hop
  · have heq : EqOn h (fun _ => c) {z : ℂ | 0 ≤ z.im} :=
      Set.EqOn.of_subset_closure (s := U) (fun z hz => hc' z hz) hc continuousOn_const
        (fun z hz => by simp only [hU, mem_setOf_eq] at hz ⊢; exact le_of_lt hz)
        (by rw [hU, closure_setOfPred_lt_im])
    intro z₁ z₂ h₁ h₂
    rw [heq h₁, heq h₂]
  · exfalso
    have ho := hop U subset_rfl hUo
    have hI : Complex.I ∈ U := by simp [hU]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho (h Complex.I) ⟨_, hI, rfl⟩
    have hmem : h Complex.I + ((ε / 2 : ℝ) : ℂ) * Complex.I ∈ h '' U := by
      apply hball
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    obtain ⟨z, hz, hzeq⟩ := hmem
    have e1 := hre z (le_of_lt hz)
    have e2 := hre Complex.I (by simp)
    rw [hzeq] at e1
    simp at e1
    linarith

end FiniteEnergyPlane.BPHL

open FiniteEnergyPlane

theorem solution (h : ℂ → ℂ)
    (hd : DifferentiableOn ℂ h {z | 0 < z.im}) (hc : ContinuousOn h {z | 0 ≤ z.im}) (C : ℝ)
    (hb : ∀ z : ℂ, 0 < z.im → ‖h z‖ ≤ C) (hreal : ∀ x : ℝ, (h x).im = 0) :
    ∀ z₁ z₂ : ℂ, 0 ≤ z₁.im → 0 ≤ z₂.im → h z₁ = h z₂ :=
  FiniteEnergyPlane.BPHL.main h hd hc C hb hreal
