-- Prove2me | solution 1 for FiniteEnergyPlane.fderivWithin_I_mul_eq_of_isJHolomorphicOn_diff
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T06:44:33.081483+00:00
-- url     : https://prove2.me/submissions/0aa4928e-6962-4c26-9d71-9c2e731287b8

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Mathlib



namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

theorem fderivWithin_I_mul_eq_of_isJHolomorphicOn_diff_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (J : E → E →L[ℝ] E) (Γ : Finset ℂ) (u : ℂ → E)
    (hu : ContDiffOn ℝ 1 u (closedBall 0 1 \ (Γ : Set ℂ)))
    (hJ : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), ContinuousAt J (u z))
    (hJJ : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ),
      (J (u z)).comp (J (u z)) = -ContinuousLinearMap.id ℝ E)
    (hhol : JHolomorphic.IsJHolomorphicOn J (ball 0 1 \ (Γ : Set ℂ)) u) :
    ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), ∀ ν : ℂ,
      fderivWithin ℝ u (closedBall 0 1) z (Complex.I * ν) =
        J (u z) (fderivWithin ℝ u (closedBall 0 1) z ν) := by
  set D : Set ℂ := closedBall 0 1 with hD
  have hΓo : IsOpen (Γ : Set ℂ)ᶜ := Γ.finite_toSet.isClosed.isOpen_compl
  have hsU : UniqueDiffOn ℝ D :=
    uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1) (by
      rw [hD, interior_closedBall _ one_ne_zero]; exact ⟨0, by simp⟩)
  have hsU' : UniqueDiffOn ℝ (D \ (Γ : Set ℂ)) := hsU.inter hΓo
  have heq : ∀ z ∈ D \ (Γ : Set ℂ), fderivWithin ℝ u (D \ (Γ : Set ℂ)) z = fderivWithin ℝ u D z :=
    fun z hz => fderivWithin_inter (hΓo.mem_nhds hz.2)
  have hcont : ContinuousOn (fderivWithin ℝ u D) (D \ (Γ : Set ℂ)) :=
    (hu.continuousOn_fderivWithin hsU' le_rfl).congr fun z hz => (heq z hz).symm
  -- the interior
  have hint : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), ∀ ν : ℂ,
      fderivWithin ℝ u D z (Complex.I * ν) = J (u z) (fderivWithin ℝ u D z ν) := by
    intro z hz ν
    have hzD : D ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hz.1) ball_subset_closedBall
    rw [fderivWithin_of_mem_nhds hzD]
    have h := (hhol z hz).2
    simp only [JHolomorphic.dbarJ] at h
    set L := fderiv ℝ u z
    have hsq : ∀ v, J (u z) (J (u z) v) = -v := fun v => by
      simpa using DFunLike.congr_fun (hJJ z ⟨ball_subset_closedBall hz.1, hz.2⟩) v
    have h1 : L 1 = -(J (u z) (L Complex.I)) := eq_neg_of_add_eq_zero_left h
    have hI : J (u z) (L 1) = L Complex.I := by rw [h1, map_neg, hsq, neg_neg]
    have hν : ν = ν.re • (1 : ℂ) + ν.im • Complex.I := by
      apply Complex.ext <;> simp
    have hIν : Complex.I * ν = ν.re • Complex.I + (-ν.im) • (1 : ℂ) := by
      apply Complex.ext <;> simp
    rw [hIν]
    conv_rhs => rw [hν]
    simp only [map_add, map_smul, hI]
    rw [h1]; simp [smul_neg]
  intro z hz ν
  have hcl : z ∈ closure (ball (0 : ℂ) 1 \ (Γ : Set ℂ)) := by
    have : z ∈ closure (ball (0 : ℂ) 1) := by rw [closure_ball _ one_ne_zero]; exact hz.1
    rw [mem_closure_iff_nhds] at this ⊢
    intro t ht
    obtain ⟨y, hy, hyb⟩ := this _ (inter_mem ht (hΓo.mem_nhds hz.2))
    exact ⟨y, hy.1, hyb, hy.2⟩
  haveI : (𝓝[ball (0 : ℂ) 1 \ (Γ : Set ℂ)] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hsub : ball (0 : ℂ) 1 \ (Γ : Set ℂ) ⊆ D \ (Γ : Set ℂ) :=
    diff_subset_diff_left ball_subset_closedBall
  have hc : Tendsto (fderivWithin ℝ u D) (𝓝[ball (0 : ℂ) 1 \ (Γ : Set ℂ)] z)
      (𝓝 (fderivWithin ℝ u D z)) := (hcont z hz).mono_left (nhdsWithin_mono _ hsub)
  have hJc : Tendsto (fun y => J (u y)) (𝓝[ball (0 : ℂ) 1 \ (Γ : Set ℂ)] z) (𝓝 (J (u z))) :=
    (hJ z hz).tendsto.comp ((hu.continuousOn z hz).mono_left (nhdsWithin_mono _ hsub))
  have hev : ∀ v : ℂ, Tendsto (fun y => fderivWithin ℝ u D y v)
      (𝓝[ball (0 : ℂ) 1 \ (Γ : Set ℂ)] z) (𝓝 (fderivWithin ℝ u D z v)) := fun v =>
    ((ContinuousLinearMap.apply ℝ E v).continuous.tendsto _).comp hc
  have hev2 : Tendsto (fun y => J (u y) (fderivWithin ℝ u D y ν))
      (𝓝[ball (0 : ℂ) 1 \ (Γ : Set ℂ)] z) (𝓝 (J (u z) (fderivWithin ℝ u D z ν))) :=
    ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous.tendsto
      (J (u z), fderivWithin ℝ u D z ν)).comp (hJc.prodMk_nhds (hev ν))
  refine tendsto_nhds_unique_of_eventuallyEq (hev _) hev2 ?_
  filter_upwards [self_mem_nhdsWithin] with y hy using hint y hy ν

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric
open scoped ContDiff

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (J : E → E →L[ℝ] E) (Γ : Finset ℂ) (u : ℂ → E)
    (hu : ContDiffOn ℝ 1 u (closedBall 0 1 \ (Γ : Set ℂ)))
    (hJ : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), ContinuousAt J (u z))
    (hJJ : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ),
      (J (u z)).comp (J (u z)) = -ContinuousLinearMap.id ℝ E)
    (hhol : JHolomorphic.IsJHolomorphicOn J (ball 0 1 \ (Γ : Set ℂ)) u) :
    ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), ∀ ν : ℂ,
      fderivWithin ℝ u (closedBall 0 1) z (Complex.I * ν) =
        J (u z) (fderivWithin ℝ u (closedBall 0 1) z ν) :=
  fderivWithin_I_mul_eq_of_isJHolomorphicOn_diff_aux J Γ u hu hJ hJJ hhol
