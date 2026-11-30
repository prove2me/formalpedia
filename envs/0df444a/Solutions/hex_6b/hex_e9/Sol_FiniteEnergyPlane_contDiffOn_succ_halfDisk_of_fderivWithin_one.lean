-- Prove2me | solution 1 for FiniteEnergyPlane.contDiffOn_succ_halfDisk_of_fderivWithin_one
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-30T11:06:06.372143+00:00
-- url     : https://prove2.me/submissions/7d48976b-865a-4349-98f1-e8515243b6de

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Operator.Bilinear



namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

theorem contDiffOn_succ_halfDisk_of_fderivWithin_one_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (u : ℂ → E) (n : ℕ)
    (hu1 : ContDiffOn ℝ 1 u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im})
    (hhol : JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} u)
    (hmaps : Set.MapsTo u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} O)
    (hun : ContDiffOn ℝ n u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im})
    (hds : ContDiffOn ℝ n (fun z => fderivWithin ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} z 1)
      {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im}) :
    ContDiffOn ℝ (n + 1) u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} := by
  set D : Set ℂ := {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} with hD
  set D₀ : Set ℂ := {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} with hD₀
  have hopen : IsOpen D₀ :=
    (isOpen_lt continuous_norm continuous_const).and (isOpen_lt continuous_const Complex.continuous_im)
  have hsub : D₀ ⊆ D := fun z hz => ⟨hz.1, hz.2.le⟩
  have hUD : UniqueDiffOn ℝ D := by
    have hset : D = Metric.ball (0 : ℂ) 1 ∩ {z : ℂ | 0 ≤ z.im} := by
      ext z; simp [hD, mem_ball_zero_iff]
    rw [hset]
    refine uniqueDiffOn_convex ((convex_ball _ _).inter ?_) ?_
    · exact convex_halfSpace_ge Complex.imLm.isLinear 0
    · refine ⟨Complex.I / 2, mem_interior_iff_mem_nhds.2 ?_⟩
      have hopen' : IsOpen (Metric.ball (0 : ℂ) 1 ∩ {z : ℂ | 0 < z.im}) :=
        Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
      refine Filter.mem_of_superset (hopen'.mem_nhds ⟨?_, ?_⟩)
        (Set.inter_subset_inter_right _ fun z (hz : 0 < z.im) => le_of_lt hz)
      · rw [mem_ball_zero_iff, norm_div, Complex.norm_I]; norm_num
      · show 0 < (Complex.I / 2).im; simp
  -- D ⊆ closure D₀
  have hclos : ∀ z ∈ D, z ∈ closure D₀ := by
    intro z hz
    rw [Metric.mem_closure_iff]
    intro ε hε
    set δ : ℝ := min ε (1 - ‖z‖) / 2 with hδ
    have hδpos : 0 < δ := by
      have : 0 < 1 - ‖z‖ := by linarith [hz.1]
      positivity
    have hδε : δ < ε := by
      have := min_le_left ε (1 - ‖z‖); rw [hδ]; linarith
    have hδz : δ < 1 - ‖z‖ := by
      have := min_le_right ε (1 - ‖z‖); rw [hδ]
      have : 0 < 1 - ‖z‖ := by linarith [hz.1]
      linarith
    refine ⟨z + (δ : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
    · calc ‖z + (δ : ℂ) * Complex.I‖ ≤ ‖z‖ + ‖(δ : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = ‖z‖ + δ := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hδpos.le]
        _ < 1 := by linarith
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      linarith [hz.2]
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hδpos.le]
      exact hδε
  -- continuity of the pieces
  have hJu : ContDiffOn ℝ n (fun z => J (u z)) D :=
    (hJ.2.1.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).comp hun hmaps
  have hfdc : ContinuousOn (fderivWithin ℝ u D) D := hu1.continuousOn_fderivWithin hUD le_rfl
  have hJuc : ContinuousOn (fun z => J (u z)) D := hJ.2.1.continuousOn.comp hu1.continuousOn hmaps
  -- the equation ∂ₜu = J(u) ∂ₛu on D
  have hCR : ∀ z ∈ D, fderivWithin ℝ u D z Complex.I = J (u z) (fderivWithin ℝ u D z 1) := by
    set f : ℂ → E := fun z => fderivWithin ℝ u D z Complex.I - J (u z) (fderivWithin ℝ u D z 1)
      with hf
    have hfc : ContinuousOn f D :=
      (hfdc.clm_apply continuousOn_const).sub (hJuc.clm_apply (hfdc.clm_apply continuousOn_const))
    have h0 : ∀ z ∈ D₀, f z = 0 := by
      intro z hz
      obtain ⟨_, hdb⟩ := hhol z hz
      have hfw : fderivWithin ℝ u D z = fderiv ℝ u z :=
        fderivWithin_of_mem_nhds (Filter.mem_of_superset (hopen.mem_nhds hz) hsub)
      have h2 := hJ.2.2 _ (hmaps (hsub hz))
      unfold JHolomorphic.dbarJ at hdb
      have happ := congrArg (J (u z)) hdb
      rw [map_add, map_zero] at happ
      have hJJ := congrArg (fun T : E →L[ℝ] E => T (fderiv ℝ u z Complex.I)) h2
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
        ContinuousLinearMap.id_apply] at hJJ
      rw [hJJ] at happ
      simp only [hf, hfw]
      rw [sub_eq_zero]
      exact (add_neg_eq_zero.1 happ).symm
    intro z hz
    have hmem := ((hfc z hz).mono hsub).mem_closure_image (hclos z hz)
    have himg : f '' D₀ ⊆ {0} := by
      rintro _ ⟨w, hw, rfl⟩; exact h0 w hw
    have hz0 : f z = 0 := by
      have := closure_mono himg hmem
      rwa [closure_singleton] at this
    exact sub_eq_zero.1 hz0
  -- the derivative as a combination
  have hrep : ∀ z ∈ D, fderivWithin ℝ u D z =
      ContinuousLinearMap.smulRightL ℝ ℂ E Complex.reCLM (fderivWithin ℝ u D z 1) +
        ContinuousLinearMap.smulRightL ℝ ℂ E Complex.imCLM (J (u z) (fderivWithin ℝ u D z 1)) := by
    intro z hz
    ext w
    rw [← hCR z hz]
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      apply Complex.ext <;> simp
    simp
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul]
  have hfd : ContDiffOn ℝ n (fderivWithin ℝ u D) D := by
    refine ContDiffOn.congr ?_ hrep
    exact (contDiffOn_const.clm_apply hds).add (contDiffOn_const.clm_apply (hJu.clm_apply hds))
  refine (contDiffOn_succ_iff_fderivWithin hUD).2 ⟨hu1.differentiableOn one_ne_zero, ?_, hfd⟩
  intro h
  exact absurd h (by simp)

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (u : ℂ → E) (n : ℕ)
    (hu1 : ContDiffOn ℝ 1 u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im})
    (hhol : JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} u)
    (hmaps : Set.MapsTo u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} O)
    (hun : ContDiffOn ℝ n u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im})
    (hds : ContDiffOn ℝ n (fun z => fderivWithin ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} z 1)
      {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im}) :
    ContDiffOn ℝ (n + 1) u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} :=
  contDiffOn_succ_halfDisk_of_fderivWithin_one_aux J O hJ u n hu1 hhol hmaps hun hds
