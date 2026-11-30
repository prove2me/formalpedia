-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.GagaC.unitAt_div_of_isGenAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:16:47.529236+00:00
-- url     : https://prove2.me/submissions/1395ba42-ff93-4706-bad8-5a03344fe6d4

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_fc.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueSection
import Definitions.hex_a6.hex_e0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_UnLocal
import Definitions.hex_92.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitAtDivOfIsGenAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open ReciprocityTheory.ChartRestriction.G.TB.ValAt ReciprocityTheory.ChartRestriction.G.PullbackSections
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.GagaC
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X}
variable {R : Type} [CommRing R] [IsLocalRing R]
namespace GlobalTheory.CompanionTheory.Ar.Flat.GagaC
theorem _root_.solution {Λ : Lat ξ Ω} {p : Cpt ξ} {a b : Ω} (ha : Λ.IsGenAt p a) (hb : Λ.IsGenAt p b) :
    unitAt ξ p (b / a) := by
  have h₁ : b ∈ Submodule.span (regAt ξ p) {a} := by
    rw [← ha.2, hb.2]; exact Submodule.mem_span_singleton_self b
  have h₂ : a ∈ Submodule.span (regAt ξ p) {b} := by
    rw [← hb.2, ha.2]; exact Submodule.mem_span_singleton_self a
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h₁
  obtain ⟨e, he⟩ := Submodule.mem_span_singleton.1 h₂
  have hc' : (c : Ω) * a = b := hc
  have he' : (e : Ω) * b = a := he
  refine ⟨div_ne_zero hb.1 ha.1, ?_, ?_⟩
  · rw [← hc', mul_div_cancel_right₀ _ ha.1]; exact c.2
  · rw [inv_div, ← he', mul_div_cancel_right₀ _ hb.1]; exact e.2
end GlobalTheory.CompanionTheory.Ar.Flat.GagaC
