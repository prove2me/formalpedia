-- Prove2me | solution 1 for JHolomorphic.exists_contDiffOn_eq_dbarJ_chart
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-06T11:02:22.899679+00:00
-- url     : https://prove2.me/submissions/cde04a43-3bd1-4d8d-91df-76733fc1d143

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations



namespace JHolomorphic

open Metric
open scoped ContDiff

theorem exists_contDiffOn_eq_dbarJ_chart_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (O : Set E) (hO : IsOpen O) (hJ : ContDiffOn ℝ ∞ J O) (r : ℝ)
    (Φ : ℂ × E → E) (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : E) r))
    (ξ : ℂ → E) (hξ : ContDiffOn ℝ ∞ ξ (closedBall 0 1))
    (hξr : ∀ z ∈ closedBall (0 : ℂ) 1, ξ z ∈ ball (0 : E) r)
    (hξO : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, ξ z) ∈ O) :
    ∃ g : ℂ → E, ContDiffOn ℝ ∞ g (closedBall 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, g z = dbarJ J (fun w => Φ (w, ξ w)) z := by
  set D : Set ℂ := closedBall 0 1 with hD
  set u : ℂ → E := fun w => Φ (w, ξ w) with hu
  have hU : UniqueDiffOn ℝ D := by
    refine uniqueDiffOn_convex (convex_closedBall _ _) ?_
    rw [interior_closedBall _ one_ne_zero]
    exact ⟨0, mem_ball_self one_pos⟩
  have hpair : ContDiffOn ℝ ∞ (fun w : ℂ => (w, ξ w)) D :=
    contDiffOn_id.prodMk hξ
  have huC : ContDiffOn ℝ ∞ u D :=
    hΦ.comp hpair (fun w hw => Set.mk_mem_prod hw (hξr w hw))
  have hdu : ContDiffOn ℝ ∞ (fderivWithin ℝ u D) D :=
    huC.fderivWithin hU (by first | exact le_rfl | simp | rfl | exact_mod_cast le_rfl)
  have hJu : ContDiffOn ℝ ∞ (fun w => J (u w)) D :=
    hJ.comp huC (fun w hw => hξO w hw)
  refine ⟨fun z => fderivWithin ℝ u D z 1 + J (u z) (fderivWithin ℝ u D z Complex.I), ?_, ?_⟩
  · exact ContDiffOn.add (hdu.clm_apply contDiffOn_const)
      (hJu.clm_apply (hdu.clm_apply contDiffOn_const))
  · intro z hz
    have hn : D ∈ nhds z :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
    simp only [dbarJ, fderivWithin_of_mem_nhds hn]

end JHolomorphic

open JHolomorphic

open Metric
open scoped ContDiff

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (O : Set E) (hO : IsOpen O) (hJ : ContDiffOn ℝ ∞ J O) (r : ℝ)
    (Φ : ℂ × E → E) (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : E) r))
    (ξ : ℂ → E) (hξ : ContDiffOn ℝ ∞ ξ (closedBall 0 1))
    (hξr : ∀ z ∈ closedBall (0 : ℂ) 1, ξ z ∈ ball (0 : E) r)
    (hξO : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, ξ z) ∈ O) :
    ∃ g : ℂ → E, ContDiffOn ℝ ∞ g (closedBall 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, g z = dbarJ J (fun w => Φ (w, ξ w)) z :=
  JHolomorphic.exists_contDiffOn_eq_dbarJ_chart_aux J O hO hJ r Φ hΦ ξ hξ hξr hξO
