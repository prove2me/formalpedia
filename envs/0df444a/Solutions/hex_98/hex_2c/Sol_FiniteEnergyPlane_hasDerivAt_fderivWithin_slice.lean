-- Prove2me | solution 1 for FiniteEnergyPlane.hasDerivAt_fderivWithin_slice
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-10T08:51:08.09683+00:00
-- url     : https://prove2.me/submissions/3919044e-e4c5-4aff-afc4-b5c62e6aa772

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Calculus.TangentCone.Real



set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology

theorem hasDerivAt_fderivWithin_slice_aux {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {I : Set ℝ} (hI : IsOpen I)
    {S : Set V} (hS : Convex ℝ S) (hS' : (interior S).Nonempty) (f g : ℝ × V → X)
    (hf : ∀ τ ∈ I, DifferentiableOn ℝ (fun x => f (τ, x)) S)
    (hg : ∀ τ ∈ I, DifferentiableOn ℝ (fun x => g (τ, x)) S)
    (hgc : ContinuousOn g (I ×ˢ S))
    (hg' : ContinuousOn (fun p : ℝ × V => fderivWithin ℝ (fun x => g (p.1, x)) S p.2) (I ×ˢ S))
    (hfg : ∀ p ∈ I ×ˢ S, HasDerivAt (fun τ => f (τ, p.2)) (g p) p.1) :
    ∀ p ∈ I ×ˢ S, HasDerivAt (fun τ => fderivWithin ℝ (fun x => f (τ, x)) S p.2)
      (fderivWithin ℝ (fun x => g (p.1, x)) S p.2) p.1 := by
  rintro ⟨τ₀, x⟩ ⟨hτ₀, hx⟩
  have hSu : UniqueDiffOn ℝ S := uniqueDiffOn_convex hS hS'
  set B : ℝ → V → V →L[ℝ] X := fun τ y => fderivWithin ℝ (fun x => g (τ, x)) S y with hB
  obtain ⟨r, hr, hrI⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hI.mem_nhds hτ₀)
  have hsub : ∀ t ∈ ball τ₀ r, Set.uIcc τ₀ t ⊆ I := by
    intro t ht
    refine Set.Subset.trans ?_ hrI
    rw [Real.closedBall_eq_Icc]
    refine Set.uIcc_subset_Icc ?_ ?_
    · rw [← Real.closedBall_eq_Icc]; exact mem_closedBall_self hr.le
    · rw [← Real.closedBall_eq_Icc]; exact ball_subset_closedBall ht
  have hgs : ∀ y ∈ S, ContinuousOn (fun τ => g (τ, y)) I := fun y hy =>
    hgc.comp (continuous_id.prodMk continuous_const).continuousOn fun τ hτ => ⟨hτ, hy⟩
  have hBs : ∀ y ∈ S, ContinuousOn (fun τ => B τ y) I := fun y hy =>
    hg'.comp (f := fun τ : ℝ => (τ, y)) (continuous_id.prodMk continuous_const).continuousOn
      fun τ hτ => ⟨hτ, hy⟩
  have key : ∀ t ∈ ball τ₀ r, fderivWithin ℝ (fun x => f (t, x)) S x =
      fderivWithin ℝ (fun x => f (τ₀, x)) S x + ∫ τ in τ₀..t, B τ x := by
    intro t ht
    have htI : t ∈ I := hrI (ball_subset_closedBall ht)
    have hgi : ∀ y ∈ S, IntervalIntegrable (fun τ => g (τ, y)) MeasureTheory.volume τ₀ t :=
      fun y hy => ((hgs y hy).mono (hsub t ht)).intervalIntegrable
    have hBi : IntervalIntegrable (fun τ => B τ x) MeasureTheory.volume τ₀ t :=
      ((hBs x hx).mono (hsub t ht)).intervalIntegrable
    have hint : ∀ y ∈ S, f (t, y) = f (τ₀, y) + ∫ τ in τ₀..t, g (τ, y) := by
      intro y hy
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun τ => f (τ, y))
        (fun τ hτ => hfg (τ, y) ⟨hsub t ht hτ, hy⟩) (hgi y hy)]
      abel
    have hI2 : HasFDerivWithinAt (fun y => ∫ τ in τ₀..t, g (τ, y)) (∫ τ in τ₀..t, B τ x) S x := by
      rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro c hc
      set ε : ℝ := c / (|t - τ₀| + 1) with hε
      have hε0 : 0 < ε := by positivity
      obtain ⟨v, hv, hvε⟩ := (isCompact_uIcc (a := τ₀) (b := t)).mem_uniformity_of_prod
        (f := fun y τ => B τ y) (s := S) (q := x)
        (hg'.comp (f := fun q : V × ℝ => (q.2, q.1)) continuous_swap.continuousOn
          fun q hq => ⟨hsub t ht hq.2, hq.1⟩) hx (Metric.dist_mem_uniformity hε0)
      obtain ⟨δ, hδ, hδv⟩ := Metric.mem_nhdsWithin_iff.1 hv
      filter_upwards [inter_mem_nhdsWithin S (ball_mem_nhds x hδ)] with y hy
      have hpt : ∀ τ ∈ Set.uIcc τ₀ t, ‖g (τ, y) - g (τ, x) - B τ x (y - x)‖ ≤ ε * ‖y - x‖ := by
        intro τ hτ
        have hτI := hsub t ht hτ
        refine (hS.inter (convex_ball x δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
          (f := fun y => g (τ, y)) (f' := fun y => B τ y) (φ := B τ x) ?_ ?_
          ⟨hx, mem_ball_self hδ⟩ hy
        · exact fun z hz => ((hg τ hτI z hz.1).hasFDerivWithinAt).mono Set.inter_subset_left
        · intro z hz
          have := hvε z (hδv ⟨hz.2, hz.1⟩) τ hτ
          rw [← dist_eq_norm]; exact le_of_lt this
      have hBapp : IntervalIntegrable (fun τ => B τ x (y - x)) MeasureTheory.volume τ₀ t :=
        (((hBs x hx).mono (hsub t ht)).clm_apply continuousOn_const).intervalIntegrable
      have heq : (∫ τ in τ₀..t, g (τ, y)) - (∫ τ in τ₀..t, g (τ, x)) -
          (∫ τ in τ₀..t, B τ x) (y - x) =
          ∫ τ in τ₀..t, (g (τ, y) - g (τ, x) - B τ x (y - x)) := by
        rw [intervalIntegral.integral_sub ((hgi y hy.1).sub (hgi x hx)) hBapp,
          intervalIntegral.integral_sub (hgi y hy.1) (hgi x hx),
          ContinuousLinearMap.intervalIntegral_apply hBi]
      rw [heq]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := ε * ‖y - x‖) fun τ hτ => hpt τ (Set.uIoc_subset_uIcc hτ)).trans ?_
      have h1 : ε * |t - τ₀| ≤ c := by
        rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg (t - τ₀)]
      calc ε * ‖y - x‖ * |t - τ₀| = (ε * |t - τ₀|) * ‖y - x‖ := by ring
        _ ≤ c * ‖y - x‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have h3 : HasFDerivWithinAt (fun y => f (t, y))
        (fderivWithin ℝ (fun x => f (τ₀, x)) S x + ∫ τ in τ₀..t, B τ x) S x :=
      ((hf τ₀ hτ₀ x hx).hasFDerivWithinAt.add hI2).congr (fun y hy => hint y hy) (hint x hx)
    exact h3.fderivWithin (hSu x hx)
  have hBb : ContinuousOn (fun τ => B τ x) (ball τ₀ r) :=
    (hBs x hx).mono (ball_subset_closedBall.trans hrI)
  have hd : HasDerivAt (fun t => ∫ τ in τ₀..t, B τ x) (B τ₀ x) τ₀ :=
    intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl
      (hBb.stronglyMeasurableAtFilter isOpen_ball τ₀ (mem_ball_self hr))
      (hBb.continuousAt (ball_mem_nhds _ hr))
  refine (hd.const_add (fderivWithin ℝ (fun x => f (τ₀, x)) S x)).congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds τ₀ hr] with t ht using key t ht

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem solution {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {I : Set ℝ} (hI : IsOpen I)
    {S : Set V} (hS : Convex ℝ S) (hS' : (interior S).Nonempty) (f g : ℝ × V → X)
    (hf : ∀ τ ∈ I, DifferentiableOn ℝ (fun x => f (τ, x)) S)
    (hg : ∀ τ ∈ I, DifferentiableOn ℝ (fun x => g (τ, x)) S)
    (hgc : ContinuousOn g (I ×ˢ S))
    (hg' : ContinuousOn (fun p : ℝ × V => fderivWithin ℝ (fun x => g (p.1, x)) S p.2) (I ×ˢ S))
    (hfg : ∀ p ∈ I ×ˢ S, HasDerivAt (fun τ => f (τ, p.2)) (g p) p.1) :
    ∀ p ∈ I ×ˢ S, HasDerivAt (fun τ => fderivWithin ℝ (fun x => f (τ, x)) S p.2)
      (fderivWithin ℝ (fun x => g (p.1, x)) S p.2) p.1 :=
  hasDerivAt_fderivWithin_slice_aux hI hS hS' f g hf hg hgc hg' hfg
