-- Prove2me | solution 1 for FiniteEnergyPlane.contDiff_and_transverse_boundary_of_isDiskCurve
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T07:07:23.630588+00:00
-- url     : https://prove2.me/submissions/5832873a-260e-4218-ba97-03f6c7fccf92

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib
import Theorems.hex_55.hex_66.Thm_FiniteEnergyPlane_fderivWithin_I_mul_eq_of_isJHolomorphicOn_diff
import Theorems.hex_6d.hex_dc.Thm_FiniteEnergyPlane_contDiff_of_contDiff_comp_of_injective_fderiv
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_fb.hex_92.Thm_FiniteEnergyPlane_isCompl_range_fderiv_map_jtilde



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

theorem tbd_hasDerivAt_ccwLoop_one (t : ℝ) :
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

theorem contDiff_and_transverse_boundary_of_isDiskCurve_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J : V 1 → V 1 →L[ℝ] V 1)
    (hJ : IsCompatibleXiStructure H J) (Γ : Finset ℂ) (u : ℂ → V 1)
    (hu : IsDiskCurve H J e z₀ (ball 0 ρ) Γ u)
    (himm : ∀ t : ℝ, Function.Injective (fderivWithin ℝ u (closedBall 0 1) (ccwLoop 1 t)))
    (c : ℝ → ℂ) (hc : HasDiskBoundary e z₀ (ball 0 ρ) u c) :
    ContDiff ℝ ∞ c ∧ Function.Periodic c 1 ∧ ∀ t : ℝ, deriv c t ≠ 0 ∧
      fderiv ℝ e (c t) (Complex.I * deriv c t) ∉
        Set.range (fderivWithin ℝ u (closedBall 0 1) (ccwLoop 1 t)) := by
  obtain ⟨hΓ, hus, hu0, hhol, -, -⟩ := hu
  obtain ⟨hcA, hwind⟩ := hc
  obtain ⟨heC, -, -, -, heinj⟩ := id he
  obtain ⟨hAC, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  set Jt := Jtilde H J with hJt
  have hn : ∀ t, ‖ccwLoop 1 t‖ = 1 := fun t => by
    simp only [ccwLoop, Complex.ofReal_one, one_mul, Complex.norm_exp_ofReal_mul_I]
  have hΓo : IsOpen (Γ : Set ℂ)ᶜ := Γ.finite_toSet.isClosed.isOpen_compl
  have hmem : ∀ t, ccwLoop 1 t ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ) := fun t =>
    ⟨by rw [mem_closedBall_zero_iff, hn], fun h => by
      have := hΓ h; rw [mem_ball_zero_iff, hn] at this; exact lt_irrefl _ this⟩
  have hccs : ContDiff ℝ ∞ (ccwLoop 1) := by
    have hr : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
    unfold ccwLoop; fun_prop
  have hCx := fderivWithin_I_mul_eq_of_isJHolomorphicOn_diff Jt Γ u (hus.of_le (by simp))
    (fun z hz => hAC.2.1.continuousOn.continuousAt (hAC.1.mem_nhds (hu0 z hz)))
    (fun z hz => hAC.2.2 _ (hu0 z hz)) hhol
  have hccont : Continuous c := by
    have h : c = fun t => (c t - z₀) + z₀ := funext fun t => by ring
    rw [h]; exact hwind.1.add continuous_const
  have hcper : Function.Periodic c 1 := fun t => by simpa using hwind.2.1 t
  have hec : (fun t => e (c t)) = fun t => u (ccwLoop 1 t) := funext fun t => ((hcA t).2).symm
  have hcs : ContDiff ℝ ∞ c :=
    contDiff_of_contDiff_comp_of_injective_fderiv e heC c hccont (fun t => heinj _ (hcA t).1)
      (by rw [hec]; exact hus.comp_contDiff hccs hmem)
  refine ⟨hcs, hcper, fun t => ?_⟩
  set T := fderivWithin ℝ u (closedBall 0 1) (ccwLoop 1 t) with hT
  have hder : fderiv ℝ e (c t) (deriv c t) = T ((2 * π : ℝ) • (Complex.I * ccwLoop 1 t)) := by
    have hDu : HasFDerivWithinAt u T (closedBall 0 1) (ccwLoop 1 t) :=
      (((hus _ (hmem t)).mono_of_mem_nhdsWithin (by
        rw [diff_eq]; exact inter_mem_nhdsWithin _ (hΓo.mem_nhds (hmem t).2))).differentiableWithinAt
          (by simp)).hasFDerivWithinAt
    have h1 := hDu.comp_hasDerivAt t (tbd_hasDerivAt_ccwLoop_one t)
      (Eventually.of_forall fun s => (hmem s).1)
    have h2 : HasDerivAt (fun s => e (c s)) (fderiv ℝ e (c t) (deriv c t)) t :=
      ((heC.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
        ((hcs.differentiable (by simp)) t).hasDerivAt
    rw [hec] at h2
    exact h2.unique h1
  have hc0 : deriv c t ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hder
    have h2 := himm t (hder.symm.trans (map_zero T).symm)
    have h3 : ‖(2 * π : ℝ) • (Complex.I * ccwLoop 1 t)‖ = 2 * π := by
      rw [norm_smul (2 * π : ℝ), norm_mul Complex.I, Complex.norm_I, hn, one_mul, mul_one,
        Real.norm_of_nonneg (by positivity)]
    rw [h2, norm_zero] at h3
    exact absurd h3 (by positivity)
  refine ⟨hc0, ?_⟩
  rintro ⟨β, hβ⟩
  have hcz : charField e (c t) ≠ 0 := fun h =>
    hwind.2.2.1 t (sub_eq_zero.2 ((hz₀.2.1 _ (hcA t).1).1 h))
  have hcompl := isCompl_range_fderiv_map_jtilde H hH J hJ e ρ he (c t) (hcA t).1 hcz
  set L := fderiv ℝ e (c t) with hL
  have hLT : ∀ ν : ℂ, ∃ β, T β = L ν := by
    intro ν
    set q : ℂ := ν / deriv c t with hq
    have hν : ν = q.re • deriv c t + q.im • (Complex.I * deriv c t) := by
      have : ν = q * deriv c t := by rw [hq, div_mul_cancel₀ _ hc0]
      conv_lhs => rw [this, ← Complex.re_add_im q]
      simp only [Complex.real_smul]; ring
    refine ⟨q.re • ((2 * π : ℝ) • (Complex.I * ccwLoop 1 t)) + q.im • β, ?_⟩
    rw [map_add, map_smul T q.re, map_smul T q.im, ← hder, hβ]
    conv_rhs => rw [hν, map_add, map_smul, map_smul]
  have htop : (⊤ : Submodule ℝ (V 1)) ≤ LinearMap.range (T : ℂ →ₗ[ℝ] V 1) := by
    rw [← hcompl.sup_eq_top]
    refine sup_le ?_ ?_
    · rintro _ ⟨ν, rfl⟩
      obtain ⟨β, h⟩ := hLT ν
      exact ⟨β, h⟩
    · rintro _ ⟨_, ⟨ν, rfl⟩, rfl⟩
      obtain ⟨β, h⟩ := hLT ν
      refine ⟨Complex.I * β, ?_⟩
      have h1 := hCx _ (hmem t) β
      rw [(hcA t).2] at h1
      show T (Complex.I * β) = Jt (e (c t)) (L ν)
      rw [← h]; exact h1
  have h4 : Module.finrank ℝ (LinearMap.range (T : ℂ →ₗ[ℝ] V 1)) ≤ 2 := by
    have := LinearMap.finrank_range_le (T : ℂ →ₗ[ℝ] V 1)
    rwa [Complex.finrank_real_complex] at this
  rw [top_le_iff.1 htop, finrank_top] at h4
  simp at h4

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric
open scoped ContDiff

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J : V 1 → V 1 →L[ℝ] V 1)
    (hJ : IsCompatibleXiStructure H J) (Γ : Finset ℂ) (u : ℂ → V 1)
    (hu : IsDiskCurve H J e z₀ (ball 0 ρ) Γ u)
    (himm : ∀ t : ℝ, Function.Injective (fderivWithin ℝ u (closedBall 0 1) (ccwLoop 1 t)))
    (c : ℝ → ℂ) (hc : HasDiskBoundary e z₀ (ball 0 ρ) u c) :
    ContDiff ℝ ∞ c ∧ Function.Periodic c 1 ∧ ∀ t : ℝ, deriv c t ≠ 0 ∧
      fderiv ℝ e (c t) (Complex.I * deriv c t) ∉
        Set.range (fderivWithin ℝ u (closedBall 0 1) (ccwLoop 1 t)) :=
  contDiff_and_transverse_boundary_of_isDiskCurve_aux H hH e ρ he z₀ hz₀ J hJ Γ u hu himm c hc
