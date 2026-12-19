-- Prove2me | solution 1 for BorsukRetracts.isANR_compact_iff_neighborhoodRetract_hilbertCube
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-19T09:01:35.247465+00:00
-- url     : https://prove2.me/submissions/b948bf0d-2e71-4630-9cb7-a389265cb8a6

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
    IsANR ClassCompactMetrizable.{0} X ↔
      ∃ A : Set HilbertCube, IsNeighborhoodRetract A ∧ Nonempty (X ≃ₜ A) := by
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
  · intro hANR
    obtain ⟨F, hF⟩ := hemb
    exact ⟨Set.range F, hANR.2 HilbertCube hQc F hF, ⟨hF.isEmbedding.toHomeomorph⟩⟩
  · rintro ⟨A, ⟨U, hUo, hAU, r, hr⟩, ⟨h⟩⟩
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
    let B : Set HilbertCube := j '' Set.range e
    have hBc : IsClosed B := hj.isClosedMap _ he.isClosed_range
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
    let W : Set Z := j ⁻¹' (G ⁻¹' U)
    have hWo : IsOpen W := (hUo.preimage G.continuous).preimage hj.continuous
    have hWU : Set.range e ⊆ W := by
      intro z hz
      have hzB : j z ∈ B := ⟨z, hz, rfl⟩
      have hg : G (j z) = ((h (eH.symm (jbH.symm ⟨j z, hzB⟩)) : A) : HilbertCube) := by
        have := congrArg (fun f : C(B, HilbertCube) => f ⟨j z, hzB⟩) hG
        exact this
      show G (j z) ∈ U
      rw [hg]
      exact hAU (h _).2
    let ρ : C(W, Set.range e) :=
      ⟨fun w => eH (h.symm (r ⟨G (j w.1), w.2⟩)), by fun_prop⟩
    refine ⟨W, hWo, hWU, ρ, fun z => ?_⟩
    apply Subtype.ext
    have hzB : j z.1 ∈ B := ⟨z.1, z.2, rfl⟩
    have hg : G (j z.1) = ((h (eH.symm (jbH.symm ⟨j z.1, hzB⟩)) : A) : HilbertCube) := by
      have := congrArg (fun f : C(B, HilbertCube) => f ⟨j z.1, hzB⟩) hG
      exact this
    have hfix : jbH.symm ⟨j z.1, hzB⟩ = z := by
      apply jbH.injective
      rw [Homeomorph.apply_symm_apply]
      rfl
    have hU' : (⟨G (j z.1), (hWU z.2 : G (j z.1) ∈ U)⟩ : U) = ⟨((h (eH.symm z) : A) : HilbertCube), hAU (h _).2⟩ := by
      apply Subtype.ext
      show G (j z.1) = _
      rw [hg, hfix]
    change e (h.symm (r ⟨G (j z.1), _⟩)) = z.1
    rw [hU', hr, Homeomorph.symm_apply_apply]
    exact congrArg Subtype.val (eH.apply_symm_apply z)
end BorsukRetracts
