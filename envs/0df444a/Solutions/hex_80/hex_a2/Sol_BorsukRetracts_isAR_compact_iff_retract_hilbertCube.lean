-- Prove2me | solution 1 for BorsukRetracts.isAR_compact_iff_retract_hilbertCube
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-19T09:00:53.935525+00:00
-- url     : https://prove2.me/submissions/75d3a261-359c-4d52-8c5f-e8b69be6bb1b

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Definitions.hex_26.hex_a8.Def_BorsukPhase2Defs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.Metrizable.Urysohn
open Topology
namespace BorsukRetracts
theorem _root_.solution {X : Type} [TopologicalSpace X]
    (hX : ClassCompactMetrizable X) :
    IsAR ClassCompactMetrizable.{0} X ↔
      ∃ A : Set HilbertCube, IsRetract A ∧ Nonempty (X ≃ₜ A) := by
  let _ : TopologicalSpace.PseudoMetrizableSpace HilbertCube := inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (ℕ → Set.Icc (0 : ℝ) 1))
  let _ : T2Space HilbertCube := inferInstanceAs (T2Space (ℕ → Set.Icc (0 : ℝ) 1))
  let _ : CompactSpace HilbertCube := inferInstanceAs (CompactSpace (ℕ → Set.Icc (0 : ℝ) 1))
  let _ : TietzeExtension HilbertCube := inferInstanceAs (TietzeExtension (ℕ → unitInterval))
  have hmet : TopologicalSpace.PseudoMetrizableSpace X := hX.1.1
  have ht2 : T2Space X := hX.1.2
  have hcomp : CompactSpace X := hX.2
  let _mX : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hQc : ClassCompactMetrizable.{0} HilbertCube := ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have hemb : ∃ F : X → HilbertCube, IsClosedEmbedding F := by
    have : TopologicalSpace.SeparableSpace X := inferInstance
    obtain ⟨F, hF⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
    exact ⟨F, hF.continuous.isClosedEmbedding hF.injective⟩
  constructor
  · intro hAR
    obtain ⟨F, hF⟩ := hemb
    exact ⟨Set.range F, hAR.2 HilbertCube hQc F hF, ⟨hF.isEmbedding.toHomeomorph⟩⟩
  · rintro ⟨A, ⟨r, hr⟩, ⟨h⟩⟩
    refine ⟨hX, ?_⟩
    intro Z _ hZ e he
    have hZc : CompactSpace Z := hZ.2
    have hZm : TopologicalSpace.PseudoMetrizableSpace Z := hZ.1.1
    have hZt : T2Space Z := hZ.1.2
    let _mZ : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
    obtain ⟨j, hj⟩ : ∃ j : Z → HilbertCube, IsClosedEmbedding j := by
      have : TopologicalSpace.SeparableSpace Z := inferInstance
      obtain ⟨F, hF⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := Z)
      exact ⟨F, hF.continuous.isClosedEmbedding hF.injective⟩
    -- B = j '' range e, closed in Q
    let B : Set HilbertCube := j '' Set.range e
    have hBc : IsClosed B := hj.isClosedMap _ he.isClosed_range
    -- homeomorphism range e ≃ B
    let jb : Set.range e → B := fun z => ⟨j z.1, ⟨z.1, z.2, rfl⟩⟩
    have hjb : Function.Bijective jb := by
      constructor
      · intro a b hab
        have := congrArg Subtype.val hab
        exact Subtype.ext (hj.injective this)
      · rintro ⟨_, z, hz, rfl⟩
        exact ⟨⟨z, hz⟩, rfl⟩
    have : CompactSpace (Set.range e) := isCompact_iff_compactSpace.mp (he.isClosed_range.isCompact)
    have hjb_cont : Continuous jb := (hj.continuous.comp continuous_subtype_val).subtype_mk _
    let jbH : Set.range e ≃ₜ B := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective jb hjb) hjb_cont
    let eH : X ≃ₜ Set.range e := he.isEmbedding.toHomeomorph
    let g : C(B, HilbertCube) :=
      ⟨fun b => ((h (eH.symm (jbH.symm b)) : A) : HilbertCube), by fun_prop⟩
    obtain ⟨G, hG⟩ := g.exists_restrict_eq hBc
    let ρ : C(Z, Set.range e) :=
      ⟨fun z => eH (h.symm (r (G (j z)))), by fun_prop⟩
    refine ⟨ρ, fun z => ?_⟩
    apply Subtype.ext
    have hzB : j z.1 ∈ B := ⟨z.1, z.2, rfl⟩
    have hg : G (j z.1) = ((h (eH.symm (jbH.symm ⟨j z.1, hzB⟩)) : A) : HilbertCube) := by
      have := congrArg (fun f : C(B, HilbertCube) => f ⟨j z.1, hzB⟩) hG
      exact this
    have hfix : jbH.symm ⟨j z.1, hzB⟩ = z := by
      apply jbH.injective
      rw [Homeomorph.apply_symm_apply]
      rfl
    change e (h.symm (r (G (j z.1)))) = z.1
    rw [hg, hr, Homeomorph.symm_apply_apply, hfix]
    exact congrArg Subtype.val (eH.apply_symm_apply z)
end BorsukRetracts
