-- Prove2me | solution 1 for FiniteEnergyPlane.exists_pos_dist_lt_of_injOn_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-06T17:10:01.053508+00:00
-- url     : https://prove2.me/submissions/7d4b5723-0da1-4ca0-bd87-f9824fe72e08

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Constructions



namespace FiniteEnergyPlane

open Metric

theorem exists_pos_dist_lt_of_injOn_isCompact {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (K : Set X) (hK : IsCompact K) (hf : ContinuousOn f K) (hinj : Set.InjOn f K)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ η > 0, ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) < η → dist x y < δ := by
  classical
  set P : Set (X × X) := (K ×ˢ K) ∩ {p | δ ≤ dist p.1 p.2} with hP
  have hPc : IsCompact P :=
    (hK.prod hK).inter_right (isClosed_le continuous_const continuous_dist)
  have hg : ContinuousOn (fun p : X × X => dist (f p.1) (f p.2)) P := by
    have h1 : ContinuousOn (fun p : X × X => f p.1) P :=
      hf.comp continuous_fst.continuousOn (fun p hp => hp.1.1)
    have h2 : ContinuousOn (fun p : X × X => f p.2) P :=
      hf.comp continuous_snd.continuousOn (fun p hp => hp.1.2)
    exact continuous_dist.comp_continuousOn (h1.prodMk h2)
  rcases P.eq_empty_or_nonempty with hPe | hPne
  · refine ⟨1, one_pos, fun x hx y hy _ => ?_⟩
    by_contra h
    have : (x, y) ∈ P := ⟨⟨hx, hy⟩, not_lt.1 h⟩
    rw [hPe] at this
    exact this
  · obtain ⟨p, hp, hpmin⟩ := hPc.exists_isMinOn hPne hg
    have hpos : 0 < dist (f p.1) (f p.2) := by
      refine dist_pos.2 fun h => ?_
      have := hinj hp.1.1 hp.1.2 h
      have h2 := hp.2
      simp only [Set.mem_setOf_eq, this, dist_self] at h2
      linarith
    refine ⟨_, hpos, fun x hx y hy hxy => ?_⟩
    by_contra h
    have hm : (x, y) ∈ P := ⟨⟨hx, hy⟩, not_lt.1 h⟩
    have := hpmin hm
    simp only [Set.mem_setOf_eq] at this
    linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric

theorem solution {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (K : Set X) (hK : IsCompact K) (hf : ContinuousOn f K) (hinj : Set.InjOn f K)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ η > 0, ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) < η → dist x y < δ :=
  exists_pos_dist_lt_of_injOn_isCompact f K hK hf hinj δ hδ
