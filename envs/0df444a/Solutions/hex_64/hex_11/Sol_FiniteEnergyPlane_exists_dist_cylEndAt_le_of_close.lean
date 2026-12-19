-- Prove2me | solution 1 for FiniteEnergyPlane.exists_dist_cylEndAt_le_of_close
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T08:05:48.874954+00:00
-- url     : https://prove2.me/submissions/ed11e0ed-c407-4a75-9932-762f41eef9e2

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor



set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

noncomputable section

/-- The real-linear map `q ↦ -2π (q.1 + i q.2)`. -/
def midLc : ℝ × ℝ →L[ℝ] ℂ :=
  (-(2 * π : ℂ)) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (Complex.I • Complex.ofRealCLM).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem midLc_apply (q : ℝ × ℝ) : midLc q = -(2 * π : ℂ) * ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) := by
  simp [midLc]
  ring

theorem midLc_add (q c : ℝ × ℝ) :
    Complex.exp (midLc (q + c)) = Complex.exp (midLc q) * Complex.exp (midLc c) := by
  rw [map_add, Complex.exp_add]

theorem mid_cyl_eq (z : ℂ) (q : ℝ × ℝ) :
    cylEndAt z q.1 q.2 = z + Complex.exp (midLc q) := by
  rw [midLc_apply]
  simp only [cylEndAt, cwLoop]
  congr 1
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem mid_norm_cyl (q : ℝ × ℝ) : ‖Complex.exp (midLc q)‖ = Real.exp (-(2 * π * q.1)) := by
  rw [Complex.norm_exp, midLc_apply]
  congr 1
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im]
  norm_num

theorem mid_hasFDerivAt_cyl (z : ℂ) (q : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => z + Complex.exp (midLc q))
      (Complex.exp (midLc q) • midLc) q := by
  have h := (midLc.hasFDerivAt (x := q)).cexp
  simpa using h.const_add z

theorem mid_fderiv_endCoord (H : V 1 → ℝ) (u : ℂ → V 1) (z : ℂ) (q : ℝ × ℝ)
    (hd : DifferentiableAt ℝ (fun y => symplCoord H (u y)) (z + Complex.exp (midLc q))) :
    fderiv ℝ (endCoord H u z) q =
      (fderiv ℝ (fun y => symplCoord H (u y)) (z + Complex.exp (midLc q))).comp
        (Complex.exp (midLc q) • midLc) := by
  have he : endCoord H u z = (fun y => symplCoord H (u y)) ∘
      (fun q : ℝ × ℝ => z + Complex.exp (midLc q)) := by
    funext q'
    simp only [endCoord, Function.comp_apply, mid_cyl_eq]
  rw [he]
  exact (hd.hasFDerivAt.comp q (mid_hasFDerivAt_cyl z q)).fderiv

theorem mid_endCoord_eq (H : V 1 → ℝ) (u : ℂ → V 1) (z : ℂ) (q : ℝ × ℝ) :
    endCoord H u z q = symplCoord H (u (z + Complex.exp (midLc q))) := by
  simp only [endCoord, mid_cyl_eq]

/-- `y ↦ (aCoord y, proj y)` is smooth on `y ≠ 0` and inverted by `(a, x) ↦ e^{2a} x`. -/
theorem mid_symplCoord (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) :
    ContDiffOn ℝ ∞ (symplCoord H) {y | y ≠ 0} ∧
      ∀ y : V 1, y ≠ 0 → Real.exp (2 * (symplCoord H y).1) • (symplCoord H y).2 = y := by
  obtain ⟨-, hp, ha, hrep, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  refine ⟨ha.prodMk hp, fun y hy => ?_⟩
  exact ((hrep y hy).2).symm

theorem mid_continuous_clm_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Continuous fun x : (ℂ →L[ℝ] F) × ℂ => x.1.comp (x.2 • midLc) :=
  continuous_fst.clm_comp (continuous_snd.smul continuous_const)

end

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

theorem deep_unif_periodic {E : Type*} [NormedAddCommGroup E] (T : ℝ) (hT : 0 < T) (x : ℝ → E)
    (hx : Continuous x) (hxT : Function.Periodic x T) (b : ℝ) (hb : 0 < b) :
    ∃ δ > 0, ∀ y y' : ℝ, |y - y'| < δ → dist (x y) (x y') < b := by
  have hu := (isCompact_Icc (a := -T) (b := 2 * T)).uniformContinuousOn_of_continuous hx.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu b hb
  refine ⟨min δ T, lt_min hδ hT, fun y y' hyy => ?_⟩
  have h1 := (le_div_iff₀ hT).1 (Int.floor_le (y / T))
  have h2 := (div_lt_iff₀ hT).1 (Int.lt_floor_add_one (y / T))
  have h3 := abs_lt.1 (hyy.trans_le (min_le_right δ T))
  rw [← hxT.sub_int_mul_eq ⌊y / T⌋ (x := y), ← hxT.sub_int_mul_eq ⌊y / T⌋ (x := y')]
  refine h _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩ ?_
  rw [Real.dist_eq, sub_sub_sub_cancel_right]
  exact hyy.trans_le (min_le_left _ _)

/-- The inverse of `midLc`. -/
noncomputable def deepInv (ξ : ℂ) : ℝ × ℝ := (-(ξ.re / (2 * π)), -(ξ.im / (2 * π)))

theorem deepInv_spec (ξ : ℂ) : midLc (deepInv ξ) = ξ := by
  rw [midLc_apply, deepInv]
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  conv_rhs => rw [← Complex.re_add_im ξ]
  ring

theorem deep_exp_inv (ζ : ℂ) (hζ : ζ ≠ 0) : Complex.exp (midLc (deepInv (Complex.log ζ))) = ζ := by
  rw [deepInv_spec, Complex.exp_log hζ]

theorem exists_dist_cylEndAt_le_of_close_aux {E : Type*} [NormedAddCommGroup E] (T : ℝ)
    (hT : 0 < T) (d c : ℝ) (x : ℝ → E) (hx : Continuous x) (hxT : Function.Periodic x T) (z₀ : ℂ)
    (r : ℝ) (hr : 0 < r) (f₀ : ℂ → ℝ × E) (hf₀ : ContinuousOn f₀ (closedBall z₀ r \ {z₀}))
    (hlim : ∀ ε > 0, ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ t : ℝ,
      dist (f₀ (cylEndAt z₀ s t)) (-T * s + d, x (-T * t + c)) ≤ ε) :
    ∀ b > 0, ∃ ε > 0, ∀ η : ℝ, 0 < η → η ≤ ε → ∀ (z : ℂ) (f : ℂ → ℝ × E), dist z z₀ < η →
      ContinuousOn f (closedBall z₀ r \ {z}) →
      (∀ s t : ℝ, Real.exp (-(2 * π * s)) < 2 * η →
        dist (f (cylEndAt z s t)) (f₀ (cylEndAt z₀ s t)) < η) →
      (∀ w ∈ closedBall z₀ r, η ≤ dist w z → η ≤ dist w z₀ → dist (f w) (f₀ w) < η) →
      ∀ s t : ℝ, Real.exp (-(2 * π * s)) ≤ r / 2 →
        dist (f (cylEndAt z s t)) (f₀ (cylEndAt z₀ s t)) ≤ b := by
  intro b hb
  -- the asymptotics in terms of the radius
  have hlim' : ∀ ε > 0, ∃ ρ > 0, ∀ q : ℝ × ℝ, ‖Complex.exp (midLc q)‖ ≤ ρ →
      dist (f₀ (z₀ + Complex.exp (midLc q))) (-T * q.1 + d, x (-T * q.2 + c)) ≤ ε := by
    intro ε hε
    obtain ⟨s₀, hs₀⟩ := hlim ε hε
    refine ⟨Real.exp (-(2 * π * s₀)), Real.exp_pos _, fun q hq => ?_⟩
    rw [mid_norm_cyl, Real.exp_le_exp] at hq
    have := hs₀ q.1 (by nlinarith [Real.pi_pos]) q.2
    rwa [mid_cyl_eq z₀ q] at this
  -- uniform continuity in the multiplicative variable
  obtain ⟨δ, hδ, hδ1, hunif⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ ζ m : ℂ, ζ ≠ 0 → ‖ζ‖ ≤ r →
      ‖ζ * m‖ ≤ r → ‖m - 1‖ < δ → dist (f₀ (z₀ + ζ * m)) (f₀ (z₀ + ζ)) ≤ b / 2 := by
    obtain ⟨ρ, hρ, hρa⟩ := hlim' (b / 8) (by positivity)
    obtain ⟨δx, hδx, hxu⟩ := deep_unif_periodic T hT x hx hxT (b / 8) (by positivity)
    have hA : IsCompact (closedBall z₀ r \ ball z₀ (ρ / 2)) := (isCompact_closedBall _ _).diff isOpen_ball
    have hAu := hA.uniformContinuousOn_of_continuous (hf₀.mono fun w hw => ⟨hw.1, fun h => hw.2 (by
      rw [mem_singleton_iff.1 h]; exact mem_ball_self (by positivity))⟩)
    obtain ⟨δA, hδA, hAd⟩ := Metric.uniformContinuousOn_iff.1 hAu (b / 2) (by positivity)
    have hlogc : Tendsto (fun m : ℂ => Complex.log m) (𝓝 1) (𝓝 0) := by
      have := (continuousAt_clog (show (1:ℂ) ∈ Complex.slitPlane by simp)).tendsto
      rwa [Complex.log_one] at this
    obtain ⟨δl, hδl, hlogd⟩ := Metric.tendsto_nhds_nhds.1 hlogc
      (min (b / 8 / T) (δx / T)) (lt_min (by positivity) (by positivity))
    refine ⟨min (1 / 2) (min δl (δA / r)), lt_min (by norm_num) (lt_min hδl (by positivity)),
      min_le_left _ _, fun ζ m hζ hζr hζm hm => ?_⟩
    have hm1 : ‖m - 1‖ < 1 / 2 := hm.trans_le (min_le_left _ _)
    have hm2 : ‖m - 1‖ < δl := hm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hm3 : ‖m - 1‖ < δA / r := hm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hm0 : m ≠ 0 := by
      intro h; rw [h] at hm1; norm_num at hm1
    have hmn : ‖m‖ ≤ 3 / 2 ∧ 1 / 2 ≤ ‖m‖ := by
      have h1 := norm_sub_norm_le m 1
      have h2 := norm_sub_norm_le 1 m
      rw [norm_one] at h1 h2
      rw [norm_sub_rev] at h2
      exact ⟨by linarith, by linarith⟩
    have hζ0 : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
    by_cases hcase : ‖ζ‖ ≤ ρ ∧ ‖ζ * m‖ ≤ ρ
    · set q := deepInv (Complex.log ζ) with hq
      set a := deepInv (Complex.log m) with ha
      have hqe : Complex.exp (midLc q) = ζ := deep_exp_inv ζ hζ
      have hae : Complex.exp (midLc a) = m := deep_exp_inv m hm0
      have hqa : Complex.exp (midLc (q + a)) = ζ * m := by rw [midLc_add, hqe, hae]
      have h1 := hρa q (by rw [hqe]; exact hcase.1)
      have h2 := hρa (q + a) (by rw [hqa]; exact hcase.2)
      rw [hqe] at h1
      rw [hqa] at h2
      have hl : ‖Complex.log m‖ < min (b / 8 / T) (δx / T) := by
        have := hlogd (x := m) (by rwa [dist_eq_norm])
        rwa [dist_zero_right] at this
      have hpi : (1:ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
      have ha1 : |a.1| ≤ ‖Complex.log m‖ := by
        rw [ha, deepInv]
        simp only [abs_neg, abs_div, abs_of_pos (show (0:ℝ) < 2 * π by positivity)]
        exact (div_le_self (abs_nonneg _) hpi).trans (Complex.abs_re_le_norm _)
      have ha2 : |a.2| ≤ ‖Complex.log m‖ := by
        rw [ha, deepInv]
        simp only [abs_neg, abs_div, abs_of_pos (show (0:ℝ) < 2 * π by positivity)]
        exact (div_le_self (abs_nonneg _) hpi).trans (Complex.abs_im_le_norm _)
      have h3 : dist ((-T * (q + a).1 + d, x (-T * (q + a).2 + c)) : ℝ × E)
          (-T * q.1 + d, x (-T * q.2 + c)) ≤ b / 8 := by
        rw [Prod.dist_eq]
        refine max_le ?_ (hxu _ _ ?_).le
        · have h4 := (ha1.trans hl.le).trans (min_le_left _ _)
          rw [le_div_iff₀ hT] at h4
          show dist (-T * (q.1 + a.1) + d) (-T * q.1 + d) ≤ b / 8
          rw [Real.dist_eq, show -T * (q.1 + a.1) + d - (-T * q.1 + d) = -(a.1 * T) by ring, abs_neg,
            abs_mul, abs_of_pos hT]
          exact h4
        · have h4 := (ha2.trans_lt hl).trans_le (min_le_right _ _)
          rw [lt_div_iff₀ hT] at h4
          show |-T * (q.2 + a.2) + c - (-T * q.2 + c)| < δx
          rw [show -T * (q.2 + a.2) + c - (-T * q.2 + c) = -(a.2 * T) by ring, abs_neg,
            abs_mul, abs_of_pos hT]
          exact h4
      have h5 := dist_triangle4 (f₀ (z₀ + ζ * m)) (-T * (q + a).1 + d, x (-T * (q + a).2 + c))
        (-T * q.1 + d, x (-T * q.2 + c)) (f₀ (z₀ + ζ))
      rw [dist_comm (-T * q.1 + d, x (-T * q.2 + c)) (f₀ (z₀ + ζ))] at h5
      linarith
    · have hboth : ρ / 2 ≤ ‖ζ‖ ∧ ρ / 2 ≤ ‖ζ * m‖ := by
        rw [norm_mul] at hcase ⊢
        rw [not_and_or, not_le, not_le] at hcase
        rcases hcase with h | h
        · exact ⟨by linarith, by nlinarith [hmn.2]⟩
        · exact ⟨by nlinarith [hmn.1], by linarith⟩
      refine (hAd (z₀ + ζ * m) ⟨?_, ?_⟩ (z₀ + ζ) ⟨?_, ?_⟩ ?_).le
      · rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, not_lt]; exact hboth.2
      · rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, not_lt]; exact hboth.1
      · rw [dist_eq_norm, show z₀ + ζ * m - (z₀ + ζ) = ζ * (m - 1) by ring, norm_mul]
        rw [lt_div_iff₀ hr] at hm3
        calc ‖ζ‖ * ‖m - 1‖ ≤ r * ‖m - 1‖ := mul_le_mul_of_nonneg_right hζr (norm_nonneg _)
          _ < δA := by linarith
  -- the displacement of the puncture is small compared with `η`
  set L : ℝ := T * (Real.log (1 + δ) / (2 * π)) with hL
  have hLpos : 0 < L := by
    have : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
    positivity
  obtain ⟨ρ, hρ, hρa⟩ := hlim' (L / 8) (by positivity)
  refine ⟨min (min (b / 2) (r / 4)) (min (ρ / 4) (L / 8)), lt_min (lt_min (by positivity)
    (by positivity)) (lt_min (by positivity) (by positivity)), ?_⟩
  intro η hη hηε z f hz hf hnear hfar
  have hηb : η ≤ b / 2 := hηε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hηr : η ≤ r / 4 := hηε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hηρ : η ≤ ρ / 4 := hηε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηL : η ≤ L / 8 := hηε.trans ((min_le_right _ _).trans (min_le_right _ _))
  set D : ℂ := z - z₀ with hD
  have hDn : ‖D‖ < η := by rwa [dist_eq_norm] at hz
  have hfar' : ∀ ζ : ℂ, 2 * η ≤ ‖ζ‖ → ‖ζ‖ ≤ r / 2 → dist (f (z + ζ)) (f₀ (z₀ + (ζ + D))) < η := by
    intro ζ h1 h2
    have he : z₀ + (ζ + D) = z + ζ := by rw [hD]; ring
    rw [he]
    have h3 : z + ζ - z₀ = ζ + D := by rw [hD]; ring
    refine hfar _ ?_ ?_ ?_
    · rw [mem_closedBall, dist_eq_norm, h3]
      exact (norm_add_le _ _).trans (by linarith)
    · rw [dist_eq_norm, add_sub_cancel_left]; linarith
    · rw [dist_eq_norm, h3]
      have := norm_sub_norm_le ζ (-D)
      rw [sub_neg_eq_add, norm_neg] at this
      linarith
  have hnear' : ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ < 2 * η → dist (f (z + ζ)) (f₀ (z₀ + ζ)) < η := by
    intro ζ h0 h1
    have h := hnear (deepInv (Complex.log ζ)).1 (deepInv (Complex.log ζ)).2 (by
      rw [← mid_norm_cyl, deep_exp_inv ζ h0]; exact h1)
    rwa [mid_cyl_eq, mid_cyl_eq, deep_exp_inv ζ h0] at h
  have hDsmall : ‖D‖ < δ * (2 * η) := by
    by_contra hcon
    push_neg at hcon
    have hD0 : 0 < ‖D‖ := lt_of_lt_of_le (by positivity) hcon
    have hD0' : D ≠ 0 := norm_pos_iff.1 hD0
    set ζ : ℂ := ((2 * η / ‖D‖ : ℝ) : ℂ) * D with hζ
    have hζn : ‖ζ‖ = 2 * η := by
      rw [hζ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      field_simp
    have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (by rw [hζn]; positivity)
    have hζD : ζ + D = ((1 + ‖D‖ / (2 * η) : ℝ) : ℂ) * ζ := by
      rw [hζ]
      have : (‖D‖ : ℂ) ≠ 0 := by exact_mod_cast hD0.ne'
      have h2 : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
      push_cast
      field_simp
    have hlamn : 1 + δ ≤ 1 + ‖D‖ / (2 * η) := by
      have := (le_div_iff₀ (show (0:ℝ) < 2 * η by positivity)).2 hcon
      linarith
    have hlampos : 0 < 1 + ‖D‖ / (2 * η) := by positivity
    have h1 := hfar' ζ hζn.ge (by rw [hζn]; linarith)
    -- limit along the radius
    have h2 : dist (f (z + ζ)) (f₀ (z₀ + ζ)) ≤ η := by
      have hseq : Tendsto (fun a : ℝ => ((a : ℝ) : ℂ) * ζ) (𝓝[<] 1) (𝓝 ζ) := by
        have : Continuous fun a : ℝ => ((a : ℝ) : ℂ) * ζ := by fun_prop
        have h := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
        simpa using h
      have hn : ∀ a ∈ Ioo (1 / 2 : ℝ) 1, (a : ℂ) * ζ ≠ 0 ∧ ‖(a : ℂ) * ζ‖ < 2 * η := by
        intro a ha
        refine ⟨mul_ne_zero (by exact_mod_cast (by linarith [ha.1] : a ≠ 0)) hζ0, ?_⟩
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [ha.1]), hζn]
        nlinarith [ha.2]
      have hev : ∀ᶠ a : ℝ in 𝓝[<] 1, a ∈ Ioo (1 / 2 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
      have hcf : Tendsto (fun a : ℝ => f (z + (a : ℂ) * ζ)) (𝓝[<] 1) (𝓝 (f (z + ζ))) := by
        have hmem : z + ζ ∈ closedBall z₀ r \ {z} := by
          refine ⟨?_, by simp [hζ0]⟩
          rw [mem_closedBall, dist_eq_norm, show z + ζ - z₀ = ζ + D by rw [hD]; ring]
          exact (norm_add_le _ _).trans (by linarith)
        refine (hf _ hmem).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.add hseq, ?_⟩)
        filter_upwards [hev] with a ha
        refine ⟨?_, by simp [(hn a ha).1]⟩
        rw [mem_closedBall, dist_eq_norm, show z + (a : ℂ) * ζ - z₀ = (a : ℂ) * ζ + D by rw [hD]; ring]
        exact (norm_add_le _ _).trans (by linarith [(hn a ha).2])
      have hcf₀ : Tendsto (fun a : ℝ => f₀ (z₀ + (a : ℂ) * ζ)) (𝓝[<] 1) (𝓝 (f₀ (z₀ + ζ))) := by
        have hmem : z₀ + ζ ∈ closedBall z₀ r \ {z₀} := by
          refine ⟨?_, by simp [hζ0]⟩
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; linarith
        refine (hf₀ _ hmem).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.add hseq, ?_⟩)
        filter_upwards [hev] with a ha
        refine ⟨?_, by simp [(hn a ha).1]⟩
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; linarith [(hn a ha).2]
      refine le_of_tendsto (hcf.dist hcf₀) ?_
      filter_upwards [hev] with a ha
      exact (hnear' _ (hn a ha).1 (hn a ha).2).le
    -- compare first coordinates
    set q := deepInv (Complex.log ζ) with hq
    set a := deepInv (Real.log (1 + ‖D‖ / (2 * η)) : ℂ) with ha
    have hqe : Complex.exp (midLc q) = ζ := deep_exp_inv ζ hζ0
    have hqa : Complex.exp (midLc (q + a)) = ζ + D := by
      rw [midLc_add, hqe, ha, deepInv_spec, ← Complex.ofReal_exp, Real.exp_log hlampos, hζD, mul_comm]
    have h3 := hρa q (by rw [hqe, hζn]; linarith)
    have h4 := hρa (q + a) (by rw [hqa]; exact (norm_add_le _ _).trans (by linarith))
    rw [hqe] at h3
    rw [hqa] at h4
    have h5 := dist_triangle4 (-T * (q + a).1 + d, x (-T * (q + a).2 + c)) (f₀ (z₀ + (ζ + D)))
      (f₀ (z₀ + ζ)) (-T * q.1 + d, x (-T * q.2 + c))
    rw [dist_comm _ (f₀ (z₀ + (ζ + D)))] at h5
    have h6 := dist_triangle_left (f₀ (z₀ + (ζ + D))) (f₀ (z₀ + ζ)) (f (z + ζ))
    have h7 : T * (Real.log (1 + ‖D‖ / (2 * η)) / (2 * π)) ≤
        dist ((-T * (q + a).1 + d, x (-T * (q + a).2 + c)) : ℝ × E) (-T * q.1 + d, x (-T * q.2 + c)) := by
      refine le_trans ?_ (le_max_left _ _ : _ ≤ max (dist (-T * (q + a).1 + d) (-T * q.1 + d)) _)
      have : a.1 = -(Real.log (1 + ‖D‖ / (2 * η)) / (2 * π)) := by
        rw [ha, deepInv]; simp
      rw [Real.dist_eq, Prod.fst_add, this]
      refine le_trans (le_of_eq ?_) (le_abs_self _)
      ring
    have h8 : L ≤ T * (Real.log (1 + ‖D‖ / (2 * η)) / (2 * π)) := by
      rw [hL]
      have := Real.log_le_log (by linarith) hlamn
      gcongr
    linarith
  -- conclusion
  intro s t hst
  rw [mid_cyl_eq z (s, t), mid_cyl_eq z₀ (s, t)]
  have hn := mid_norm_cyl (s, t)
  set ζ := Complex.exp (midLc (s, t)) with hζ
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  rw [← hn] at hst
  rcases lt_or_ge ‖ζ‖ (2 * η) with h | h
  · exact (hnear' ζ hζ0 h).le.trans (by linarith)
  · have h1 := hfar' ζ h hst
    have hζpos : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
    have hm : ζ * (1 + D / ζ) = ζ + D := by field_simp
    have h2 := hunif ζ (1 + D / ζ) hζ0 (by linarith) (by
      rw [hm]; exact (norm_add_le _ _).trans (by linarith)) (by
      rw [add_sub_cancel_left, norm_div, div_lt_iff₀ hζpos]
      exact hDsmall.trans_le (mul_le_mul_of_nonneg_left h hδ.le))
    rw [hm] at h2
    exact (dist_triangle _ _ _).trans (by linarith)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Real

theorem solution {E : Type*} [NormedAddCommGroup E] (T : ℝ)
    (hT : 0 < T) (d c : ℝ) (x : ℝ → E) (hx : Continuous x) (hxT : Function.Periodic x T) (z₀ : ℂ)
    (r : ℝ) (hr : 0 < r) (f₀ : ℂ → ℝ × E) (hf₀ : ContinuousOn f₀ (closedBall z₀ r \ {z₀}))
    (hlim : ∀ ε > 0, ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ t : ℝ,
      dist (f₀ (cylEndAt z₀ s t)) (-T * s + d, x (-T * t + c)) ≤ ε) :
    ∀ b > 0, ∃ ε > 0, ∀ η : ℝ, 0 < η → η ≤ ε → ∀ (z : ℂ) (f : ℂ → ℝ × E), dist z z₀ < η →
      ContinuousOn f (closedBall z₀ r \ {z}) →
      (∀ s t : ℝ, Real.exp (-(2 * π * s)) < 2 * η →
        dist (f (cylEndAt z s t)) (f₀ (cylEndAt z₀ s t)) < η) →
      (∀ w ∈ closedBall z₀ r, η ≤ dist w z → η ≤ dist w z₀ → dist (f w) (f₀ w) < η) →
      ∀ s t : ℝ, Real.exp (-(2 * π * s)) ≤ r / 2 →
        dist (f (cylEndAt z s t)) (f₀ (cylEndAt z₀ s t)) ≤ b :=
  FiniteEnergyPlane.exists_dist_cylEndAt_le_of_close_aux T hT d c x hx hxT z₀ r hr f₀ hf₀ hlim
