-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.modelChart_integrableOn_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:47:27.779896+00:00
-- url     : https://prove2.me/submissions/729e2bdf-070a-4a56-a685-77344ce8dc7b

import Mathlib
import Definitions.hex_2f.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsModelPtsIntegrable
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_a2.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicSectionOfPotentialStatement
import Definitions.hex_c6.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralModelFormulaStatement
import Definitions.hex_34.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ModelPointsIntegrableStatementHolds
import Theorems.hex_81.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Giv_modelChart_integrableOn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open MeasureTheory Filter Topology ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo
  GroundTheory.Heights₂.Heights.LowerBoundFree
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {n : ℕ} (χ : Fin n → OpenPartialHomeomorph X (Fin e → ℂ))
    (φ : OpenPartialHomeomorph X (Fin e → ℂ))
    (hσ : ∀ k, AnalyticOnNhd ℂ (φ ∘ (χ k).symm) ((χ k).target ∩ (χ k).symm ⁻¹' φ.source))
    (hcov : ∀ x, ∃ k, x ∈ (χ k).source) (v : X → ℝ)
    (hv : ∀ k, ∀ Q ⊆ (χ k).target, IsCompact Q → IntegrableOn (fun y => v ((χ k).symm y)) Q) :
    LocallyIntegrableOn (fun y => v (φ.symm y)) φ.target := by
  intro y hy
  obtain ⟨k, hk⟩ := hcov (φ.symm y)
  have hWo : IsOpen (φ.target ∩ φ.symm ⁻¹' (χ k).source) :=
    φ.isOpen_inter_preimage_symm (χ k).open_source
  obtain ⟨Q, hQn, hQs, hQc⟩ := local_compact_nhds (hWo.mem_nhds ⟨hy, hk⟩)
  exact ⟨Q, mem_nhdsWithin_of_mem_nhds hQn, modelChart_integrableOn (χ k) φ (hσ k) v (hv k) hQc hQs⟩
end GlobalTheory.CompanionTheory.Ar.Giv
