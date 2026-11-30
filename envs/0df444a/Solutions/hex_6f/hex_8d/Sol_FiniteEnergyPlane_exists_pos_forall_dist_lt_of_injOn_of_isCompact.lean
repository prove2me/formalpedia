-- Prove2me | solution 1 for FiniteEnergyPlane.exists_pos_forall_dist_lt_of_injOn_of_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-27T10:38:35.167067+00:00
-- url     : https://prove2.me/submissions/fa3249ef-9db3-4c40-97aa-63968e1e670c

import Mathlib



namespace FiniteEnergyPlane

open Metric Filter Topology

/-- A map that is continuous and injective on a compact set `K` has a continuous inverse on its
image at every point: if `f x` is close to `f x₀` (with `x, x₀ ∈ K`), then `x` is close to `x₀`. -/
theorem exists_pos_forall_dist_lt_of_injOn_of_isCompact_aux {X Y : Type*} [MetricSpace X]
    [MetricSpace Y] (f : X → Y) (K : Set X) (hK : IsCompact K) (hf : ContinuousOn f K)
    (hinj : Set.InjOn f K) (x₀ : X) (hx₀ : x₀ ∈ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, dist (f x) (f x₀) < δ → dist x x₀ < ε := by
  set K' := K \ ball x₀ ε
  have hK' : IsCompact K' := hK.diff isOpen_ball
  have hcK' : IsCompact (f '' K') := hK'.image_of_continuousOn (hf.mono Set.diff_subset)
  have hnot : f x₀ ∉ f '' K' := by
    rintro ⟨x, ⟨hxK, hxb⟩, hfx⟩
    have := hinj hxK hx₀ hfx
    subst this
    exact hxb (mem_ball_self hε)
  obtain ⟨δ, hδ, hδb⟩ := (hcK'.isClosed.isOpen_compl).mem_nhds hnot |> Metric.mem_nhds_iff.1
  refine ⟨δ, hδ, fun x hx hd => ?_⟩
  by_contra hcon
  have hxK' : x ∈ K' := ⟨hx, fun h => hcon (mem_ball.1 h)⟩
  exact hδb (mem_ball.2 hd) ⟨x, hxK', rfl⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology

theorem solution {X Y : Type*} [MetricSpace X]
    [MetricSpace Y] (f : X → Y) (K : Set X) (hK : IsCompact K) (hf : ContinuousOn f K)
    (hinj : Set.InjOn f K) (x₀ : X) (hx₀ : x₀ ∈ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, dist (f x) (f x₀) < δ → dist x x₀ < ε :=
  exists_pos_forall_dist_lt_of_injOn_of_isCompact_aux f K hK hf hinj x₀ hx₀ ε hε
