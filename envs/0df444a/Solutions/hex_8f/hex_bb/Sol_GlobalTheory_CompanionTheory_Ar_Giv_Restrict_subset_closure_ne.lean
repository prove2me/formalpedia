-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.Restrict.subset_closure_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:25:25.708744+00:00
-- url     : https://prove2.me/submissions/5b19eccc-db01-47d0-875e-a6f79cf1c328

import Mathlib
import Definitions.hex_ba.hex_eb.Def_ReciprocityTheory_AnalyticForms_LeviForms_UnifInt
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_5f.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PHyperplaneDivisible
import Definitions.hex_1d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformRestrictionStatementHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.Restrict
noncomputable section
open ReciprocityTheory.AnForm.M.SimpleNormalCrossingSliceCharts Set
variable {X : Type} [TopologicalSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv.Restrict
theorem _root_.solution {e : ℕ} (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (i : Fin e)
    {S : Set X} (hS : IsOpen S) (hSs : S ⊆ ψ.source) : S ⊆ closure {y ∈ S | ψ y i ≠ 0} := by
  intro y hy
  have hΩ : IsOpen (ψ.target ∩ ψ.symm ⁻¹' S) := ψ.isOpen_inter_preimage_symm hS
  have hD : Dense {z : Fin e → ℂ | z i ≠ 0} :=
    (dense_compl_singleton (0 : ℂ)).preimage (isOpenMap_eval i)
  have hmem : ψ y ∈ ψ.target ∩ ψ.symm ⁻¹' S :=
    ⟨ψ.map_source (hSs hy), by
      show ψ.symm (ψ y) ∈ S
      rw [ψ.left_inv (hSs hy)]; exact hy⟩
  have hz : ψ y ∈ closure ((ψ.target ∩ ψ.symm ⁻¹' S) ∩ {z : Fin e → ℂ | z i ≠ 0}) :=
    hD.open_subset_closure_inter hΩ hmem
  have h1 := (ψ.continuousAt_symm hmem.1).continuousWithinAt.mem_closure_image hz
  rw [ψ.left_inv (hSs hy)] at h1
  refine closure_mono ?_ h1
  rintro _ ⟨z, ⟨⟨hz1, hz2⟩, hz3⟩, rfl⟩
  refine ⟨hz2, ?_⟩
  rw [ψ.right_inv hz1]
  exact hz3
end GlobalTheory.CompanionTheory.Ar.Giv.Restrict
