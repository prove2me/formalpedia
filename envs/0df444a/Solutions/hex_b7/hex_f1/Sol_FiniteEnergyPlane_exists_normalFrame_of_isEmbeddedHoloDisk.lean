-- Prove2me | solution 1 for FiniteEnergyPlane.exists_normalFrame_of_isEmbeddedHoloDisk
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T11:49:03.80248+00:00
-- url     : https://prove2.me/submissions/ad4af5a1-8090-4349-b473-e46cce44f333
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib
import Theorems.hex_a4.hex_69.Thm_FiniteEnergyPlane_fderivWithin_closedBall_I_mul_eq_of_isJHolomorphicOn
import Theorems.hex_6d.hex_dc.Thm_FiniteEnergyPlane_contDiff_of_contDiff_comp_of_injective_fderiv
import Theorems.hex_fe.hex_54.Thm_FiniteEnergyPlane_exists_jtilde_complex_frame
import Theorems.hex_e8.hex_bb.Thm_FiniteEnergyPlane_hasLoopWind_xiCoordC_fderiv_charField
import Theorems.hex_5d.hex_01.Thm_FiniteEnergyPlane_exists_contDiffOn_closedBall_det_ne_zero_smul_boundary
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_72.hex_58.Thm_FiniteEnergyPlane_hasLoopWind_mul
import Theorems.hex_89.hex_a9.Thm_FiniteEnergyPlane_hasLoopWind_ccwLoop_pow
import Theorems.hex_eb.hex_71.Thm_FiniteEnergyPlane_hasLoopWind_re_mul_add_im_mul
import Theorems.hex_ce.hex_e8.Thm_FiniteEnergyPlane_hasLoopWind_of_re_conj_mul_pos
import Theorems.hex_84.hex_4e.Thm_FiniteEnergyPlane_exists_hasLoopWind
import Theorems.hex_c1.hex_ea.Thm_FiniteEnergyPlane_hasLoopWind_unique



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem fr_hasLoopWind_const (c : ℂ) (hc : c ≠ 0) : HasLoopWind (fun _ => c) 0 := by
  refine ⟨continuous_const, fun _ => rfl, fun _ => hc, fun _ => Complex.arg c, continuous_const,
    fun _ => ?_, by simp⟩
  exact (Complex.norm_mul_exp_arg_mul_I c).symm

theorem fr_hasLoopWind_congr {f g : ℝ → ℂ} {k : ℤ} (h : HasLoopWind f k) (hfg : ∀ t, f t = g t) :
    HasLoopWind g k := by
  have : f = g := funext hfg
  exact this ▸ h

theorem fr_hasDerivAt_ccwLoop_one (t : ℝ) :
    HasDerivAt (ccwLoop 1) ((2 * π : ℝ) • (Complex.I * ccwLoop 1 t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (((2 * π * s : ℝ) : ℂ) * Complex.I))
      (((2 * π : ℝ) : ℂ) * Complex.I) t := by
    have := (((hasDerivAt_id t).const_mul (2 * π)).ofReal_comp).mul_const Complex.I
    simpa using this
  have h2 := (h1.cexp).const_mul ((1 : ℝ) : ℂ)
  have hfun : ccwLoop 1 = fun s : ℝ => ((1 : ℝ) : ℂ) *
      Complex.exp (((2 * π * s : ℝ) : ℂ) * Complex.I) := by
    funext s; rfl
  rw [hfun]
  refine h2.congr_deriv ?_
  rw [Complex.real_smul]
  push_cast
  ring

theorem fr_norm_ccwLoop_one (s : ℝ) : ‖ccwLoop 1 s‖ = 1 := by
  simp only [ccwLoop, Complex.ofReal_one, one_mul]
  rw [Complex.norm_exp_ofReal_mul_I]

theorem fr_ccwLoop_periodic : Function.Periodic (ccwLoop 1) 1 := by
  intro t
  simp only [ccwLoop, Complex.ofReal_one, one_mul]
  rw [show (((2 * π * (t + 1) : ℝ)) : ℂ) * Complex.I =
      ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem fr_ccwLoop_contDiff : ContDiff ℝ ∞ (ccwLoop 1) := by
  unfold ccwLoop
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => ((2 * π * t : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  exact contDiff_const.mul (ContDiff.cexp (h1.mul (contDiff_const (c := Complex.I))))

/-- `a = a.re • 1 + a.im • i` pushed through a real-linear map. -/
theorem fr_clm_apply_complex {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℂ →L[ℝ] F) (a : ℂ) : L a = a.re • L 1 + a.im • L Complex.I := by
  conv_lhs => rw [← Complex.re_add_im a]
  rw [show (a.re : ℂ) + a.im * Complex.I = a.re • (1 : ℂ) + a.im • Complex.I by
    simp [Complex.real_smul]]
  rw [map_add, map_smul, map_smul]

theorem fr_complex_smul_prod (a : ℂ) (w : ℂ × ℂ) :
    a • w = a.re • w + a.im • (Complex.I • w) := by
  ext <;> simp [Complex.ext_iff] <;> ring

/-- Two vectors of `ℂ²` with nonzero determinant are `ℂ`-independent. -/
theorem fr_eq_zero_of_det (a b : ℂ) (τ ν : ℂ × ℂ) (hd : τ.1 * ν.2 - τ.2 * ν.1 ≠ 0)
    (hτ : τ ≠ 0) (h : a • τ + b • ν = 0) : a = 0 ∧ b = 0 := by
  have h1 : a * τ.1 + b * ν.1 = 0 := by
    have := congrArg Prod.fst h; simpa using this
  have h2 : a * τ.2 + b * ν.2 = 0 := by
    have := congrArg Prod.snd h; simpa using this
  have hb : b = 0 := by
    have : b * (τ.1 * ν.2 - τ.2 * ν.1) = 0 := by linear_combination τ.1 * h2 - τ.2 * h1
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hd
  subst hb
  refine ⟨?_, rfl⟩
  have : a • τ = 0 := by simpa using h
  rcases smul_eq_zero.mp this with h | h
  · exact h
  · exact absurd h hτ

theorem exists_normalFrame_of_isEmbeddedHoloDisk_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) :
    ∃ N : ℂ → ℂ →L[ℝ] V 1, ContDiffOn ℝ ∞ N (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ ν : ℂ,
        N z (Complex.I * ν) = Jtilde H J₀ (u₀ z) (N z ν)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ a b : ℂ,
        fderivWithin ℝ u₀ (closedBall 0 1) z a + N z b = 0 → a = 0 ∧ b = 0) ∧
      ∀ t : ℝ, N (ccwLoop 1 t) 1 ∈ Set.range (fderiv ℝ e (c₀ t)) := by
  classical
  obtain ⟨⟨-, hu, hu0, hhol, -, -⟩, -, hDinj⟩ := hu₀
  simp only [Finset.coe_empty, Set.diff_empty] at hu hu0 hhol hDinj
  obtain ⟨hcA, hwind⟩ := hc₀
  obtain ⟨heC, hρ, hmaps, -, heinj⟩ := id he
  obtain ⟨hAC, -⟩ := jtilde_isAlmostComplexOn H hH J₀ hJ₀
  obtain ⟨Φ, Ψ, σ, hΦ, hΨ, hΨΦ, hΦΨ, hΦI, hσc, hσim, hTS⟩ :=
    exists_jtilde_complex_frame H hH J₀ hJ₀
  set D : Set ℂ := closedBall (0 : ℂ) 1 with hD
  set Jt := Jtilde H J₀ with hJt
  -- basic facts
  have hne0 : ∀ x : V 1, H x = 1 → x ≠ 0 := by
    intro x hx h0
    have := hH.2.2 x hx
    rw [h0, map_zero] at this
    exact lt_irrefl _ this
  have hball : ∀ t, c₀ t ∈ ball (0 : ℂ) ρ := fun t =>
    ball_subset_ball hρ.le (hcA t).1
  have hSe : ∀ t, H (e (c₀ t)) = 1 := fun t => hmaps (hball t)
  have hud : UniqueDiffOn ℝ D :=
    uniqueDiffOn_convex (convex_closedBall 0 1) (by
      rw [interior_closedBall (0 : ℂ) one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
  have hmemD : ∀ t, ccwLoop 1 t ∈ D := fun t => by
    simp [hD, fr_norm_ccwLoop_one]
  have hmaps0 : Set.MapsTo u₀ D {y | y ≠ 0} := fun z hz => hu0 z hz
  -- the tangent map
  set T : ℂ → ℂ →L[ℝ] V 1 := fun z => fderivWithin ℝ u₀ D z with hT
  have hTc : ContDiffOn ℝ ∞ T D := hu.fderivWithin hud (by simp)
  have hCx : ∀ z ∈ D, ∀ ν : ℂ, T z (Complex.I * ν) = Jt (u₀ z) (T z ν) :=
    fderivWithin_closedBall_I_mul_eq_of_isJHolomorphicOn Jt u₀ (hu.of_le (by simp))
      (fun z hz => (hAC.2.1.continuousOn.continuousAt (hAC.1.mem_nhds (hu0 z hz))))
      (fun z hz => hAC.2.2 _ (hu0 z hz)) hhol
  -- the frame coordinate of the tangent line
  set τ : ℂ → ℂ × ℂ := fun z => Ψ (u₀ z) (T z 1) with hτdef
  have hτc : ContDiffOn ℝ ∞ τ D :=
    ((hΨ.comp hu hmaps0).clm_apply (hTc.clm_apply contDiffOn_const))
  have hTa : ∀ z ∈ D, ∀ a : ℂ, T z a = Φ (u₀ z) (a • τ z) := by
    intro z hz a
    rw [fr_complex_smul_prod, map_add, map_smul, map_smul, hΦI _ (hu0 z hz), hτdef]
    simp only
    rw [hΦΨ _ (hu0 z hz), ← hCx z hz, mul_one, fr_clm_apply_complex]
  have hτ0 : ∀ z ∈ D, τ z ≠ 0 := by
    intro z hz h0
    have h1 : T z 1 = 0 := by
      rw [← hΦΨ _ (hu0 z hz) (T z 1)]
      change Φ (u₀ z) (τ z) = 0
      rw [h0, map_zero]
    exact one_ne_zero ((hDinj z hz) (h1.trans (map_zero _).symm))
  -- the boundary parameter loop is smooth
  have hc₀cont : Continuous c₀ := by
    have h : (fun t => c₀ t) = fun t => (c₀ t - z₀) + z₀ := funext fun t => by ring
    rw [show c₀ = fun t => c₀ t from rfl, h]
    exact hwind.1.add continuous_const
  have hc₀per : Function.Periodic c₀ 1 := fun t => by
    have := hwind.2.1 t
    simpa using this
  have huγ : ContDiff ℝ ∞ (fun t => u₀ (ccwLoop 1 t)) :=
    hu.comp_contDiff fr_ccwLoop_contDiff hmemD
  have hc₀s : ContDiff ℝ ∞ c₀ :=
    contDiff_of_contDiff_comp_of_injective_fderiv e heC c₀ hc₀cont
      (fun t => heinj _ (hball t)) (by
        have : (fun t => e (c₀ t)) = fun t => u₀ (ccwLoop 1 t) :=
          funext fun t => ((hcA t).2).symm
        rw [this]; exact huγ)
  -- the derivative relation on the boundary
  have hder : ∀ t, fderiv ℝ e (c₀ t) (deriv c₀ t) =
      T (ccwLoop 1 t) ((2 * π : ℝ) • (Complex.I * ccwLoop 1 t)) := by
    intro t
    have hDuw : HasFDerivWithinAt u₀ (T (ccwLoop 1 t)) D (ccwLoop 1 t) :=
      ((hu.differentiableOn (by simp)) _ (hmemD t)).hasFDerivWithinAt
    have h1 : HasDerivAt (fun s => u₀ (ccwLoop 1 s))
        (T (ccwLoop 1 t) ((2 * π : ℝ) • (Complex.I * ccwLoop 1 t))) t :=
      hDuw.comp_hasDerivAt t (fr_hasDerivAt_ccwLoop_one t) (Eventually.of_forall hmemD)
    have h2 : HasDerivAt (fun s => e (c₀ s)) (fderiv ℝ e (c₀ t) (deriv c₀ t)) t :=
      ((heC.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
        ((hc₀s.differentiable (by simp)) t).hasDerivAt
    have h3 : (fun s => e (c₀ s)) = fun s => u₀ (ccwLoop 1 s) :=
      funext fun s => ((hcA s).2).symm
    rw [h3] at h2
    exact h2.unique h1
  -- `e` maps into `S`, so its tangent vectors are tangent to `S`
  have htan : ∀ c ∈ ball (0 : ℂ) ρ, ∀ v : ℂ, fderiv ℝ H (e c) (fderiv ℝ e c v) = 0 := by
    intro c hc v
    have hev : (fun z => H (e z)) =ᶠ[𝓝 c] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds hc] with z hz using hmaps hz
    have h1 : fderiv ℝ (fun z => H (e z)) c = 0 := by
      rw [hev.fderiv_eq]; exact fderiv_const_apply _
    have h2 : fderiv ℝ (fun z => H (e z)) c = (fderiv ℝ H (e c)).comp (fderiv ℝ e c) :=
      fderiv_comp c ((hH.1.differentiable (by simp)) _) ((heC.differentiable (by simp)) _)
    have := congrArg (fun L => L v) (h2.symm.trans h1)
    simpa using this
  -- the boundary loop `w`
  set w : ℝ → ℂ × ℂ := fun t =>
    Ψ (e (c₀ t)) (fderiv ℝ e (c₀ t) (Complex.I * deriv c₀ t)) with hwdef
  have hΨe : ContDiff ℝ ∞ (fun t => Ψ (e (c₀ t))) :=
    hΨ.comp_contDiff (heC.comp hc₀s) (fun t => hne0 _ (hSe t))
  have hDe : ContDiff ℝ ∞ (fun t => fderiv ℝ e (c₀ t)) :=
    (heC.fderiv_right (m := ∞) (by simp)).comp hc₀s
  have hdc : ContDiff ℝ ∞ (deriv c₀) := hc₀s.iterate_deriv 1
  have hwc : ContDiff ℝ ∞ w :=
    hΨe.clm_apply (hDe.clm_apply (contDiff_const.mul hdc))
  have hdper : Function.Periodic (deriv c₀) 1 := fun t => by
    have h := deriv_comp_add_const (f := c₀) (a := (1 : ℝ)) (x := t)
    rw [← h]
    congr 1
    funext s
    exact hc₀per s
  have hwp : Function.Periodic w 1 := fun t => by
    simp only [hwdef, hc₀per t, hdper t]
  -- the algebraic identity on the boundary
  set ζV : ℝ → ℂ := fun t =>
    (Ψ (e (c₀ t)) (fderiv ℝ e (c₀ t) (charField e (c₀ t)))).2 with hζVdef
  set φ : ℝ → ℂ := fun t =>
    (τ (ccwLoop 1 t)).1 * (w t).2 - (τ (ccwLoop 1 t)).2 * (w t).1 with hφdef
  have hlam : ∀ t (v : ℂ), (liouville (e (c₀ t)) (fderiv ℝ e (c₀ t) v) : ℂ) =
      -Complex.I * (Ψ (e (c₀ t)) (fderiv ℝ e (c₀ t) v)).1 := by
    intro t v
    rw [((hTS _ (hSe t)) _ (htan _ (hball t) v)).1]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hkey : ∀ t, ccwLoop 1 t * φ t =
      ((-(‖deriv c₀ t‖ ^ 2 / (2 * π)) : ℝ) : ℂ) * ζV t := by
    intro t
    set x := e (c₀ t) with hx
    set L := fderiv ℝ e (c₀ t) with hL
    set a := deriv c₀ t with ha
    set ζ₀ := ccwLoop 1 t with hζ₀
    set p₁ : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp ((Ψ x).comp L) with hp₁
    set p₂ : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp ((Ψ x).comp L) with hp₂
    have hx0 : x ≠ 0 := hne0 _ (hSe t)
    -- `Ψ x (L a) = (2π i ζ₀) • τ ζ₀`
    have h1 : Ψ x (L a) = ((2 * π : ℝ) • (Complex.I * ζ₀)) • τ ζ₀ := by
      have hxu : x = u₀ ζ₀ := (hcA t).2.symm
      rw [hL, ha, hder t, hTa _ (hmemD t), hxu]
      exact hΨΦ _ (hu0 _ (hmemD t)) _
    have hτ1 : (τ ζ₀).1 * ((2 * π : ℝ) • (Complex.I * ζ₀)) = p₁ a := by
      have := congrArg Prod.fst h1
      simp only [hp₁, ContinuousLinearMap.coe_comp', Function.comp_apply,
        ContinuousLinearMap.coe_fst'] at this ⊢
      rw [this]; simp [mul_comm]
    have hτ2 : (τ ζ₀).2 * ((2 * π : ℝ) • (Complex.I * ζ₀)) = p₂ a := by
      have := congrArg Prod.snd h1
      simp only [hp₂, ContinuousLinearMap.coe_comp', Function.comp_apply,
        ContinuousLinearMap.coe_snd'] at this ⊢
      rw [this]; simp [mul_comm]
    have hw1 : (w t).1 = p₁ (Complex.I * a) := rfl
    have hw2 : (w t).2 = p₂ (Complex.I * a) := rfl
    have hV : ζV t = p₂ (charField e (c₀ t)) := rfl
    -- `p₁ = i λ` on tangent vectors
    have hp1lam : ∀ v : ℂ, p₁ v = Complex.I * (liouville x (L v) : ℂ) := fun v =>
      ((hTS _ (hSe t)) _ (htan _ (hball t) v)).1
    have hchar : charField e (c₀ t) =
        ⟨liouville x (L Complex.I), -liouville x (L 1)⟩ := rfl
    -- expand everything in the real basis `1, i`
    have e1 := fr_clm_apply_complex p₁ a
    have e2 := fr_clm_apply_complex p₂ a
    have e3 := fr_clm_apply_complex p₁ (Complex.I * a)
    have e4 := fr_clm_apply_complex p₂ (Complex.I * a)
    have e5 := fr_clm_apply_complex p₂ (charField e (c₀ t))
    have hre : (Complex.I * a).re = -a.im := by simp
    have him : (Complex.I * a).im = a.re := by simp
    rw [hre, him] at e3 e4
    rw [hchar] at e5
    simp only at e5
    have hn : (‖a‖ ^ 2 : ℝ) = a.re ^ 2 + a.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hπ : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hgoal : ((2 * π : ℝ) • (Complex.I * ζ₀)) * (ζ₀ * φ t) =
        ((2 * π : ℝ) • (Complex.I * ζ₀)) *
          (((-(‖a‖ ^ 2 / (2 * π)) : ℝ) : ℂ) * p₂ (charField e (c₀ t))) := by
      have hφt : φ t = (τ ζ₀).1 * (w t).2 - (τ ζ₀).2 * (w t).1 := rfl
      rw [hφt, hw1, hw2, hchar, e5, e3, e4]
      have lhs : ((2 * π : ℝ) • (Complex.I * ζ₀)) *
          (ζ₀ * ((τ ζ₀).1 * ((-a.im) • p₂ 1 + a.re • p₂ Complex.I) -
            (τ ζ₀).2 * ((-a.im) • p₁ 1 + a.re • p₁ Complex.I))) =
          ζ₀ * (p₁ a * ((-a.im) • p₂ 1 + a.re • p₂ Complex.I) -
            p₂ a * ((-a.im) • p₁ 1 + a.re • p₁ Complex.I)) := by
        rw [← hτ1, ← hτ2]; ring
      rw [lhs, e1, e2, hp1lam 1, hp1lam Complex.I]
      rw [hn]
      simp only [Complex.real_smul]
      push_cast
      field_simp
      ring_nf
    have hc : ((2 * π : ℝ) • (Complex.I * ζ₀)) ≠ 0 := by
      rw [Complex.real_smul]
      refine mul_ne_zero hπ (mul_ne_zero hI ?_)
      rw [← norm_ne_zero_iff, hζ₀, fr_norm_ccwLoop_one]; exact one_ne_zero
    exact mul_left_cancel₀ hc hgoal

  -- continuity and periodicity of the boundary loops
  have hτγ : Continuous (fun t => τ (ccwLoop 1 t)) :=
    hτc.continuousOn.comp_continuous fr_ccwLoop_contDiff.continuous hmemD
  have hφc : Continuous φ :=
    ((hτγ.fst).mul (hwc.continuous.snd)).sub ((hτγ.snd).mul (hwc.continuous.fst))
  have hφp : Function.Periodic φ 1 := fun t => by
    simp only [hφdef, fr_ccwLoop_periodic t, hwp t]
  have hΨec : Continuous (fun t => Ψ (e (c₀ t))) := hΨe.continuous
  have hDec : Continuous (fun t => fderiv ℝ e (c₀ t)) := hDe.continuous
  have hcharc : Continuous (fun t => charField e (c₀ t)) := by
    have hA : Continuous fun t => (Ψ (e (c₀ t)) (fderiv ℝ e (c₀ t) Complex.I)).1 :=
      (hΨec.clm_apply (hDec.clm_apply continuous_const)).fst
    have hB : Continuous fun t => (Ψ (e (c₀ t)) (fderiv ℝ e (c₀ t) 1)).1 :=
      (hΨec.clm_apply (hDec.clm_apply continuous_const)).fst
    have heq : (fun t => charField e (c₀ t)) = fun t =>
        (((-Complex.I * (Ψ (e (c₀ t)) (fderiv ℝ e (c₀ t) Complex.I)).1).re : ℂ) +
          ((-(-Complex.I * (Ψ (e (c₀ t)) (fderiv ℝ e (c₀ t) 1)).1).re : ℝ) : ℂ) * Complex.I) := by
      funext t
      rw [← hlam t Complex.I, ← hlam t 1]
      apply Complex.ext <;> simp [charField, dt, ds]
    rw [heq]
    fun_prop
  have hζVc : Continuous ζV := (hΨec.clm_apply (hDec.clm_apply hcharc)).snd
  have hζVp : Function.Periodic ζV 1 := fun t => by
    simp only [hζVdef, hc₀per t]
  -- the characteristic direction lies in `ξ`
  have hlamV : ∀ t, liouville (e (c₀ t)) (fderiv ℝ e (c₀ t) (charField e (c₀ t))) = 0 := by
    intro t
    have h0 := fr_clm_apply_complex ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp
      ((Ψ (e (c₀ t))).comp (fderiv ℝ e (c₀ t)))) (charField e (c₀ t))
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.coe_fst'] at h0
    rw [((hTS _ (hSe t)) _ (htan _ (hball t) (charField e (c₀ t)))).1,
      ((hTS _ (hSe t)) _ (htan _ (hball t) 1)).1,
      ((hTS _ (hSe t)) _ (htan _ (hball t) Complex.I)).1] at h0
    have hre : (charField e (c₀ t)).re =
        liouville (e (c₀ t)) (fderiv ℝ e (c₀ t) Complex.I) := rfl
    have him : (charField e (c₀ t)).im = -liouville (e (c₀ t)) (fderiv ℝ e (c₀ t) 1) := rfl
    rw [hre, him] at h0
    simp only [Complex.real_smul] at h0
    have h1 : Complex.I *
        (liouville (e (c₀ t)) (fderiv ℝ e (c₀ t) (charField e (c₀ t))) : ℂ) = 0 := by
      rw [h0]; push_cast; ring
    have h2 := (mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero
    exact_mod_cast h2
  have hpi : ∀ t, piXi H (e (c₀ t)) (fderiv ℝ e (c₀ t) (charField e (c₀ t))) =
      fderiv ℝ e (c₀ t) (charField e (c₀ t)) := fun t => by
    simp [piXi, hlamV t]
  have hχ : HasLoopWind
      (fun t => xiCoordC H (e (c₀ t)) (fderiv ℝ e (c₀ t) (charField e (c₀ t)))) 1 :=
    hasLoopWind_xiCoordC_fderiv_charField H hH e ρ he z₀ hz₀ c₀ (fun t => (hcA t).1) hwind
  have hχ' : ∀ t, xiCoordC H (e (c₀ t)) (fderiv ℝ e (c₀ t) (charField e (c₀ t))) =
      ((ζV t).re : ℂ) * 1 + ((ζV t).im : ℂ) * σ (e (c₀ t)) := by
    intro t
    have := ((hTS _ (hSe t)) _ (htan _ (hball t) (charField e (c₀ t)))).2
    rw [hpi t] at this
    rw [mul_one]
    exact this
  have hζV0 : ∀ t, ζV t ≠ 0 := by
    intro t h0
    have := hχ.2.2.1 t
    apply this
    simp only
    rw [hχ' t, h0]
    simp
  obtain ⟨k, hk⟩ := exists_hasLoopWind ζV hζVc hζVp hζV0
  have hσc' : Continuous fun t => σ (e (c₀ t)) :=
    hσc.comp_continuous (heC.continuous.comp hc₀cont) hSe
  have hσp : Function.Periodic (fun t => σ (e (c₀ t))) 1 := fun t => by
    simp only [hc₀per t]
  have hm := hasLoopWind_re_mul_add_im_mul hk (fr_hasLoopWind_const 1 one_ne_zero) hσc' hσp
    (fun t => by simpa using hσim _ (hSe t))
  have hk1 : k + 0 = 1 := hasLoopWind_unique hm (fr_hasLoopWind_congr hχ hχ')
  have hζV1 : HasLoopWind ζV 1 := by
    have : k = 1 := by simpa using hk1
    rw [← this]; exact hk
  -- the winding number of `φ` vanishes
  have ha0 : ∀ t, deriv c₀ t ≠ 0 := by
    intro t h0
    have h1 := hder t
    rw [h0, map_zero] at h1
    have h2 : (2 * π : ℝ) • (Complex.I * ccwLoop 1 t) = 0 :=
      hDinj _ (hmemD t) (h1.symm.trans (map_zero _).symm)
    rw [Complex.real_smul] at h2
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h (by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0))
    · rcases mul_eq_zero.mp h with h | h
      · exact Complex.I_ne_zero h
      · have := fr_norm_ccwLoop_one t
        rw [h, norm_zero] at this
        exact zero_ne_one this
  have hneg : HasLoopWind (fun t => ((-(‖deriv c₀ t‖ ^ 2 / (2 * π)) : ℝ) : ℂ)) 0 := by
    have := hasLoopWind_of_re_conj_mul_pos (g := fun _ => (-1 : ℂ))
      (fr_hasLoopWind_const (-1) (by norm_num))
      (f := fun t => ((-(‖deriv c₀ t‖ ^ 2 / (2 * π)) : ℝ) : ℂ)) (by fun_prop)
      (fun t => by simp only [hdper t]) (fun t => by
        have := norm_pos_iff.mpr (ha0 t)
        simp only [map_neg, map_one, neg_mul, one_mul, Complex.neg_re, Complex.ofReal_re]
        have : 0 < ‖deriv c₀ t‖ ^ 2 / (2 * π) := by positivity
        linarith)
    exact this
  have hprod := hasLoopWind_mul hneg hζV1
  have hφ0 : ∀ t, φ t ≠ 0 := by
    intro t h0
    have h1 := hkey t
    rw [h0, mul_zero] at h1
    have h2 : ((-(‖deriv c₀ t‖ ^ 2 / (2 * π)) : ℝ) : ℂ) ≠ 0 := by
      have := norm_pos_iff.mpr (ha0 t)
      have : 0 < ‖deriv c₀ t‖ ^ 2 / (2 * π) := by positivity
      exact_mod_cast (by linarith : (-(‖deriv c₀ t‖ ^ 2 / (2 * π)) : ℝ) ≠ 0)
    exact mul_ne_zero h2 (hζV0 t) h1.symm
  obtain ⟨j, hj⟩ := exists_hasLoopWind φ hφc hφp hφ0
  have h2 := hasLoopWind_mul (hasLoopWind_ccwLoop_pow 1) hj
  have h3 := fr_hasLoopWind_congr h2 (fun t => by rw [pow_one, hkey t])
  have hj0 : j = 0 := by
    have := hasLoopWind_unique h3 hprod
    push_cast at this
    linarith
  have hφw : HasLoopWind φ 0 := hj0 ▸ hj
  -- extend to the disk
  obtain ⟨ν, hνc, hνdet, hνbd⟩ :=
    exists_contDiffOn_closedBall_det_ne_zero_smul_boundary τ hτc hτ0 w hwc hwp hφw
  refine ⟨fun z => (Φ (u₀ z)).comp ((ContinuousLinearMap.id ℝ ℂ).smulRight (ν z)),
    ?_, ?_, ?_, ?_⟩
  · rw [contDiffOn_clm_apply]
    intro b
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_id', id_eq]
    exact (hΦ.comp hu hmaps0).clm_apply (hνc.const_smul b)
  · intro z hz b
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_id', id_eq]
    rw [mul_smul, hΦI _ (hu0 z hz)]
  · intro z hz a b hab
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_id', id_eq] at hab
    have hT' : fderivWithin ℝ u₀ (closedBall 0 1) z a = Φ (u₀ z) (a • τ z) := hTa z hz a
    rw [hT', ← map_add] at hab
    have := congrArg (Ψ (u₀ z)) hab
    rw [hΨΦ _ (hu0 z hz), map_zero] at this
    exact fr_eq_zero_of_det a b (τ z) (ν z) (hνdet z hz) (hτ0 z hz) this
  · intro t
    obtain ⟨r, hr⟩ := hνbd t
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_id', id_eq]
    rw [one_smul, hr, (hcA t).2, map_smul]
    change r • Φ (e (c₀ t)) (Ψ (e (c₀ t)) (fderiv ℝ e (c₀ t) (Complex.I * deriv c₀ t))) ∈ _
    rw [hΦΨ _ (hne0 _ (hSe t))]
    exact ⟨r • (Complex.I * deriv c₀ t), by rw [map_smul]⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) :
    ∃ N : ℂ → ℂ →L[ℝ] V 1, ContDiffOn ℝ ∞ N (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ ν : ℂ,
        N z (Complex.I * ν) = Jtilde H J₀ (u₀ z) (N z ν)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ a b : ℂ,
        fderivWithin ℝ u₀ (closedBall 0 1) z a + N z b = 0 → a = 0 ∧ b = 0) ∧
      ∀ t : ℝ, N (ccwLoop 1 t) 1 ∈ Set.range (fderiv ℝ e (c₀ t)) :=
  exists_normalFrame_of_isEmbeddedHoloDisk_aux H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀
