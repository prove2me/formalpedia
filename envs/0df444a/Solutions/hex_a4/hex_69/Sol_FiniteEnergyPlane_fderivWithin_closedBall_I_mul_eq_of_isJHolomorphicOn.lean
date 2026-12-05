-- Prove2me | solution 1 for FiniteEnergyPlane.fderivWithin_closedBall_I_mul_eq_of_isJHolomorphicOn
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T11:51:29.371247+00:00
-- url     : https://prove2.me/submissions/3c53aa1d-4c94-436d-8cb7-2e05216076ae

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Mathlib



namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem fderivWithin_closedBall_I_mul_eq_of_isJHolomorphicOn_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (J : E → E →L[ℝ] E) (u : ℂ → E) (hu : ContDiffOn ℝ 1 u (closedBall 0 1))
    (hJ : ∀ z ∈ closedBall (0 : ℂ) 1, ContinuousAt J (u z))
    (hJJ : ∀ z ∈ closedBall (0 : ℂ) 1, (J (u z)).comp (J (u z)) = -ContinuousLinearMap.id ℝ E)
    (hhol : JHolomorphic.IsJHolomorphicOn J (ball 0 1) u) :
    ∀ z ∈ closedBall (0 : ℂ) 1, ∀ ν : ℂ,
      fderivWithin ℝ u (closedBall 0 1) z (Complex.I * ν) =
        J (u z) (fderivWithin ℝ u (closedBall 0 1) z ν) := by
  intro z hz ν
  have hud : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall 0 1) (by
      rw [interior_closedBall (0 : ℂ) one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
  -- the identity in the open disk
  have hin : Set.EqOn (fun z => fderivWithin ℝ u (closedBall 0 1) z (Complex.I * ν))
      (fun z => J (u z) (fderivWithin ℝ u (closedBall 0 1) z ν)) (ball 0 1) := by
    intro w hw
    have hnhds : closedBall (0 : ℂ) 1 ∈ 𝓝 w :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hw) ball_subset_closedBall
    simp only
    rw [fderivWithin_of_mem_nhds hnhds]
    obtain ⟨-, hdbar⟩ := hhol w hw
    unfold JHolomorphic.dbarJ at hdbar
    set L := fderiv ℝ u w with hL
    have h1 : L 1 = -J (u w) (L Complex.I) := eq_neg_of_add_eq_zero_left hdbar
    have hJJw := hJJ w (ball_subset_closedBall hw)
    have hJ2 : ∀ v, J (u w) (J (u w) v) = -v := fun v => by
      have := congrArg (fun T => T v) hJJw
      simpa using this
    have hI : L Complex.I = J (u w) (L 1) := by
      rw [h1, map_neg, hJ2, neg_neg]
    have hlin : ∀ a : ℂ, L a = a.re • L 1 + a.im • L Complex.I := by
      intro a
      conv_lhs => rw [← Complex.re_add_im a]
      rw [show (a.re : ℂ) + a.im * Complex.I = a.re • (1 : ℂ) + a.im • Complex.I by
        simp [Complex.real_smul]]
      rw [map_add, map_smul, map_smul]
    rw [hlin (Complex.I * ν), hlin ν]
    have hre : (Complex.I * ν).re = -ν.im := by simp
    have him : (Complex.I * ν).im = ν.re := by simp
    rw [hre, him, map_add, map_smul, map_smul, ← hI, hI, hJ2]
    rw [neg_smul, smul_neg]
    abel
  -- continuity on the closed disk
  have hcf : ContinuousOn (fun z => fderivWithin ℝ u (closedBall 0 1) z) (closedBall 0 1) :=
    hu.continuousOn_fderivWithin hud le_rfl
  have hcJ : ContinuousOn (fun z => J (u z)) (closedBall 0 1) := fun w hw =>
    (hJ w hw).comp_continuousWithinAt (hu.continuousOn w hw)
  have hf : ContinuousOn (fun z => fderivWithin ℝ u (closedBall 0 1) z (Complex.I * ν))
      (closedBall 0 1) := hcf.clm_apply continuousOn_const
  have hg : ContinuousOn (fun z => J (u z) (fderivWithin ℝ u (closedBall 0 1) z ν))
      (closedBall 0 1) := hcJ.clm_apply (hcf.clm_apply continuousOn_const)
  have hcl : closedBall (0 : ℂ) 1 ⊆ closure (ball 0 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
  exact hin.of_subset_closure hf hg ball_subset_closedBall hcl hz

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (J : E → E →L[ℝ] E) (u : ℂ → E) (hu : ContDiffOn ℝ 1 u (closedBall 0 1))
    (hJ : ∀ z ∈ closedBall (0 : ℂ) 1, ContinuousAt J (u z))
    (hJJ : ∀ z ∈ closedBall (0 : ℂ) 1, (J (u z)).comp (J (u z)) = -ContinuousLinearMap.id ℝ E)
    (hhol : JHolomorphic.IsJHolomorphicOn J (ball 0 1) u) :
    ∀ z ∈ closedBall (0 : ℂ) 1, ∀ ν : ℂ,
      fderivWithin ℝ u (closedBall 0 1) z (Complex.I * ν) =
        J (u z) (fderivWithin ℝ u (closedBall 0 1) z ν) :=
  fderivWithin_closedBall_I_mul_eq_of_isJHolomorphicOn_aux J u hu hJ hJJ hhol
