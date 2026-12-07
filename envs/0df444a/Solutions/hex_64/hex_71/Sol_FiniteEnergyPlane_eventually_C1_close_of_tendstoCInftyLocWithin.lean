-- Prove2me | solution 1 for FiniteEnergyPlane.eventually_C1_close_of_tendstoCInftyLocWithin
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-06T12:39:40.472466+00:00
-- url     : https://prove2.me/submissions/34bedee5-0579-4223-b823-0b80ff695ade

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk



namespace FiniteEnergyPlane

open Metric Filter

theorem eventually_C1_close_of_tendstoCInftyLocWithin_aux (v : ℕ → ℂ → V 1) (u : ℂ → V 1)
    (hvu : TendstoCInftyLocWithin v u (closedBall 0 1) ∅) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ z ∈ closedBall (0 : ℂ) 1, ‖v k z - u z‖ ≤ δ ∧
      ‖fderivWithin ℝ (v k) (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ := by
  have hK : closedBall (0 : ℂ) 1 ⊆ closedBall 0 1 \ ∅ := by simp
  have h0 := hvu _ hK (isCompact_closedBall 0 1) 0
  have h1 := hvu _ hK (isCompact_closedBall 0 1) 1
  rw [Metric.tendstoUniformlyOn_iff] at h0 h1
  have hU : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall 0 1)
      ⟨0, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds 0 one_pos)⟩
  filter_upwards [h0 δ hδ, h1 δ hδ] with k hk0 hk1
  intro z hz
  constructor
  · have := hk0 z hz
    rw [dist_comm, dist_eq_norm, iteratedFDerivWithin_zero_eq_comp,
      iteratedFDerivWithin_zero_eq_comp] at this
    simp only [Function.comp] at this
    rw [← map_sub, LinearIsometryEquiv.norm_map] at this
    exact this.le
  · have := hk1 z hz
    rw [dist_comm, dist_eq_norm] at this
    refine ContinuousLinearMap.opNorm_le_bound _ hδ.le fun h => ?_
    have e1 : (fderivWithin ℝ (v k) (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z) h =
        (iteratedFDerivWithin ℝ 1 (v k) (closedBall 0 1) z -
          iteratedFDerivWithin ℝ 1 u (closedBall 0 1) z) (fun _ => h) := by
      simp only [ContinuousMultilinearMap.sub_apply, ContinuousLinearMap.sub_apply,
        iteratedFDerivWithin_one_apply (hU z hz)]
    rw [e1]
    calc _ ≤ ‖iteratedFDerivWithin ℝ 1 (v k) (closedBall 0 1) z -
          iteratedFDerivWithin ℝ 1 u (closedBall 0 1) z‖ * ∏ i : Fin 1, ‖(fun _ => h) i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ δ * ‖h‖ := by
          simp only [Finset.univ_unique, Finset.prod_singleton]
          gcongr

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter

theorem solution (v : ℕ → ℂ → V 1) (u : ℂ → V 1)
    (hvu : TendstoCInftyLocWithin v u (closedBall 0 1) ∅) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ z ∈ closedBall (0 : ℂ) 1, ‖v k z - u z‖ ≤ δ ∧
      ‖fderivWithin ℝ (v k) (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ :=
  eventually_C1_close_of_tendstoCInftyLocWithin_aux v u hvu δ hδ
