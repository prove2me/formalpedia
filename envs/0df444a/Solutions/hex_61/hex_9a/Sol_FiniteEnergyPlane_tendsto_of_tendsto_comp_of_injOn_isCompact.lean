-- Prove2me | solution 1 for FiniteEnergyPlane.tendsto_of_tendsto_comp_of_injOn_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T22:01:34.062637+00:00
-- url     : https://prove2.me/submissions/94014b1f-b13d-4049-8557-40508b4d6067

import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact



set_option autoImplicit false

namespace FiniteEnergyPlane

open Filter Topology

theorem tendsto_of_tendsto_comp_of_injOn_isCompact_aux {α X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {K : Set X} (hK : IsCompact K) {f : X → Y}
    (hf : ContinuousOn f K) (hinj : Set.InjOn f K) {l : Filter α} {w : α → X}
    (hw : ∀ a, w a ∈ K) {z : X} (hz : z ∈ K) (h : Tendsto (fun a => f (w a)) l (𝓝 (f z))) :
    Tendsto w l (𝓝 z) := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g : K → Y := fun x => f x
  have hg : Continuous g := hf.restrict
  have hginj : Function.Injective g := fun x y hxy => Subtype.ext (hinj x.2 y.2 hxy)
  have hemb := (hg.isClosedEmbedding hginj).isEmbedding
  let w' : α → K := fun a => ⟨w a, hw a⟩
  have h' : Tendsto w' l (𝓝 ⟨z, hz⟩) := by
    rw [hemb.tendsto_nhds_iff]
    exact h
  exact (continuous_subtype_val.tendsto _).comp h'

end FiniteEnergyPlane

open FiniteEnergyPlane

open Filter Topology

theorem solution {α X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {K : Set X} (hK : IsCompact K) {f : X → Y}
    (hf : ContinuousOn f K) (hinj : Set.InjOn f K) {l : Filter α} {w : α → X}
    (hw : ∀ a, w a ∈ K) {z : X} (hz : z ∈ K) (h : Tendsto (fun a => f (w a)) l (𝓝 (f z))) :
    Tendsto w l (𝓝 z) :=
  tendsto_of_tendsto_comp_of_injOn_isCompact_aux hK hf hinj hw hz h
