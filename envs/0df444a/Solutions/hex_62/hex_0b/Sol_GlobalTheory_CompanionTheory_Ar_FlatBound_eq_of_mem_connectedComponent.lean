-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlatBound.eq_of_mem_connectedComponent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:23:17.375797+00:00
-- url     : https://prove2.me/submissions/eb17fdad-6e7c-47a2-b410-29309e844707

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_f7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionBoundaryClosedAndCodense
import Definitions.hex_56.hex_62.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PotentialBoundedPshBoth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlatBound
namespace GlobalTheory.CompanionTheory.Ar.FlatBound
theorem _root_.solution {X : Type} [TopologicalSpace X] [CompactSpace X]
    [LocallyConnectedSpace X] {v : X → ℝ} (hv : Continuous v)
    (hloc : ∀ (x : X) (V : Set X), IsOpen V → x ∈ V → (∀ y ∈ V, v y ≤ v x) →
      ∀ᶠ y in 𝓝 x, v y = v x) {x y : X} (hxy : y ∈ connectedComponent x) : v y = v x := by
  have hKo : IsOpen (connectedComponent x) := isOpen_connectedComponent
  have hKc : IsClosed (connectedComponent x) := isClosed_connectedComponent
  obtain ⟨m, hmK, hm⟩ := hKc.isCompact.exists_isMaxOn ⟨x, mem_connectedComponent⟩ hv.continuousOn
  have hKm : connectedComponent m = connectedComponent x := (connectedComponent_eq hmK).symm
  have hTc : IsClosed (connectedComponent x ∩ v ⁻¹' {v m}) :=
    hKc.inter (isClosed_singleton.preimage hv)
  have hTo : IsOpen (connectedComponent x ∩ v ⁻¹' {v m}) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hyK, hyv⟩
    have hyv' : v y = v m := hyv
    have hev := hloc y _ hKo hyK (fun z hz => by rw [hyv']; exact hm hz)
    filter_upwards [hev, hKo.mem_nhds hyK] with z hz hzK
    exact ⟨hzK, by simp [hz, hyv']⟩
  have hsub : connectedComponent m ⊆ connectedComponent x ∩ v ⁻¹' {v m} :=
    IsClopen.connectedComponent_subset ⟨hTc, hTo⟩ ⟨hmK, rfl⟩
  rw [hKm] at hsub
  have h1 : v y = v m := (hsub hxy).2
  have h2 : v x = v m := (hsub mem_connectedComponent).2
  rw [h1, h2]
end GlobalTheory.CompanionTheory.Ar.FlatBound
