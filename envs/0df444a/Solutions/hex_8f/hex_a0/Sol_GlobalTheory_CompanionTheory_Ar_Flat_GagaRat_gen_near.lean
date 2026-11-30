-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.GagaRat.gen_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:05:21.357402+00:00
-- url     : https://prove2.me/submissions/99b5ce76-d27f-4371-adea-93a9839a7c18

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_75.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GagaLineGeneratorComplexStatement
import Definitions.hex_52.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperModelGenericFibreCompareStatement
import Definitions.hex_f9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeBasisPullbackDominantStatement
import Definitions.hex_1c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermStalkClosedPointToBaseChange
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_e2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgClosedTensorIsDomainStatement
import Definitions.hex_db.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GagaLineGeneratorEmbedding
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_84.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_exists_open_mem_regAt
import Theorems.hex_42.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_span_singleton_eq_of_unitAt
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.GagaRat
variable {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
namespace GlobalTheory.CompanionTheory.Ar.Flat.GagaRat
theorem _root_.solution {ξ : Sp Ω ⟶ X} {L : Lat ξ Ω} (hVB : L.IsVB 1 ⊤) {p : Cpt ξ} {t : Ω} (ht : L.IsGenAt p t) :
    ∃ V : X.Opens, p.1 ∈ V ∧ ∀ q : Cpt ξ, q.1 ∈ V → L.IsGenAt q t := by
  obtain ⟨U, hU, b, -, hq⟩ := hVB p trivial
  have hs : ∀ q : Cpt ξ, q.1 ∈ U → L q = Submodule.span (regAt ξ q) {b 0} := fun q hqU => by
    have := (hq q trivial hqU).2
    rwa [Set.range_unique] at this
  have hb0 : b 0 ≠ 0 := (hq p trivial hU).1.ne_zero 0
  have h1 : t ∈ Submodule.span (regAt ξ p) {b 0} := by
    rw [← hs p hU, ht.2]; exact Submodule.mem_span_singleton_self t
  have h2 : b 0 ∈ Submodule.span (regAt ξ p) {t} := by
    rw [← ht.2, hs p hU]; exact Submodule.mem_span_singleton_self _
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.1 h2
  have hu' : (u : Ω) * b 0 = t := hu
  have hv' : (v : Ω) * t = b 0 := hv
  have huv : (v : Ω) * (u : Ω) = 1 := by
    have : (v : Ω) * (u : Ω) * b 0 = 1 * b 0 := by rw [_root_.mul_assoc, hu', hv', _root_.one_mul]
    exact mul_right_cancel₀ hb0 this
  have hu0 : (u : Ω) ≠ 0 := right_ne_zero_of_mul_eq_one huv
  have hui : (u : Ω)⁻¹ = v := (eq_inv_of_mul_eq_one_left huv).symm
  obtain ⟨V₁, m₁, H₁⟩ := exists_open_mem_regAt ξ p (u : Ω) u.2
  obtain ⟨V₂, m₂, H₂⟩ := exists_open_mem_regAt ξ p (v : Ω) v.2
  refine ⟨U ⊓ V₁ ⊓ V₂, ⟨⟨hU, m₁⟩, m₂⟩, fun q hqV => ⟨ht.1, ?_⟩⟩
  rw [hs q hqV.1.1]
  refine (span_singleton_eq_of_unitAt (u := (u : Ω)) ⟨hu0, H₁ q hqV.1.2, ?_⟩ ?_).symm
  · rw [hui]; exact H₂ q hqV.2
  · exact hu'.symm
end GlobalTheory.CompanionTheory.Ar.Flat.GagaRat
