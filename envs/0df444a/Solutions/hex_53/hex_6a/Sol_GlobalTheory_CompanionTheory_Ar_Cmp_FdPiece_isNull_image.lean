-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.FdPiece.isNull_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:22:14.054682+00:00
-- url     : https://prove2.me/submissions/edfdca0d-7d69-4e2f-9eac-a0d32bb4e077

import Mathlib
import Definitions.hex_f8.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SimilitudeFactorFormGroupBoundedOfTestSupport
import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_de.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagDomainCellCoordinatesStatement
import Definitions.hex_82.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityPropertiesStatement
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
import Definitions.hex_77.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OrthoStatementPf
import Definitions.hex_32.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPf
import Definitions.hex_e6.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfC
import Definitions.hex_94.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfC
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_51.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfF
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableMonomialMulConjComplexGaussian
import Definitions.hex_b9.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CcPreserving

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Matrix NumberField ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.Cmp
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.FdPiece
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cmp.FdPiece
theorem _root_.solution {e : ℕ} {Y : Type} [TopologicalSpace Y] (A : FinHolAtlas e Y)
    {D Z : Set (Fin e → ℂ)} {Φ : (Fin e → ℂ) → Y}
    (hP : ∀ z ∈ D, ∃ W, z ∈ W ∧ W ⊆ D ∧ IsParam A W Φ) (hZ : Z ⊆ D) (h0 : volume Z = 0) :
    IsNull A (Φ '' Z) := by
  choose! W hzW _ hWp using hP
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable (fun z : D => W z)
    (fun z => (hWp z z.2).1)
  intro j
  have hsub : (A.chart j).target ∩ (A.chart j).symm ⁻¹' (Φ '' Z) ⊆
      ⋃ t ∈ T, (A.chart j ∘ Φ) '' (Z ∩ (W t ∩ Φ ⁻¹' (A.chart j).source)) := by
    rintro u ⟨hu, z, hz, e⟩
    have hz' : z ∈ ⋃ t : D, W t := Set.mem_iUnion.2 ⟨⟨z, hZ hz⟩, hzW z (hZ hz)⟩
    rw [← hT] at hz'
    obtain ⟨t, ht, hzt⟩ := Set.mem_iUnion₂.1 hz'
    refine Set.mem_iUnion₂.2 ⟨t, ht, z, ⟨hz, hzt, ?_⟩, ?_⟩
    · show Φ z ∈ (A.chart j).source
      rw [e]
      exact (A.chart j).map_target hu
    · show A.chart j (Φ z) = u
      rw [e]
      exact (A.chart j).right_inv hu
  refine measure_mono_null hsub ((measure_biUnion_null_iff hTc).2 fun t _ => ?_)
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (fun z hz => ?_)
    (measure_mono_null Set.inter_subset_left h0)
  exact (((hWp t t.2).2.2.2 j z hz.2).differentiableAt.restrictScalars ℝ).differentiableWithinAt
end GlobalTheory.CompanionTheory.Ar.Cmp.FdPiece
