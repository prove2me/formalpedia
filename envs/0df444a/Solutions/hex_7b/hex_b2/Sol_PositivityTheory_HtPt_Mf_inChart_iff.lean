-- Prove2me | solution 1 for PositivityTheory.HtPt.Mf.inChart_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:44:24.740906+00:00
-- url     : https://prove2.me/submissions/90cbd111-966b-494b-9af2-e09bb429fa29

import Mathlib
import Definitions.hex_87.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrData
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_47.hex_d6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFullLevelAt
import Definitions.hex_e0.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsClopenSpecializationsGenPt
import Definitions.hex_f6.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermGenPtInjectiveRangeRegAt
import Definitions.hex_e2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EssFiniteTypeOfFiniteDimensional
import Definitions.hex_43.hex_76.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MfBase
import Definitions.hex_5c.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MfCoords
import Theorems.hex_7b.hex_a4.Thm_PositivityTheory_HtPt_Mf_le_preimage_of_cpt
import Theorems.hex_32.hex_9b.Thm_PositivityTheory_HtPt_Mf_genMap_germ_eq
import Theorems.hex_ad.hex_f2.Thm_GlobalTheory_TuplePoint_valR_pullRatio


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.XR
open scoped CategoryTheory.Obj
open GlobalTheory.ProjSpace GlobalTheory.Points GlobalTheory.TuplePoint
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mf
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {o : Type} [CommRing o] [Algebra o Ω] {n : ℕ} {t : Fin (n + 1) → Ω} {ht : t ≠ 0}
  {ξ : Sp Ω ⟶ X} {i : X ⟶ PSpace o n}
namespace PositivityTheory.HtPt.Mf
theorem _root_.solution (hξ : IsCptGen ξ) (hi : ξ ≫ i = point o t ht) (c : Fin (n + 1)) (q : Cpt ξ) :
    InChart ξ t c q ↔ q.1 ∈ i ⁻¹ᵁ chart o n c := by
  have key : ∀ (d : Fin (n + 1)) (hd : q.1 ∈ i ⁻¹ᵁ chart o n d) (c' : Fin (n + 1)),
      genMap ξ q ((X.presheaf.germ _ q.1 hd).hom (pullRatio i (i ⁻¹ᵁ chart o n d) d le_rfl c')) = t c' / t d := by
    intro d hd c'
    rw [genMap_germ_eq ξ q hd]
    exact valR_pullRatio hi (le_preimage_of_cpt ξ q hd) le_rfl c'
  have hne : ∀ d : Fin (n + 1), q.1 ∈ i ⁻¹ᵁ chart o n d → t d ≠ 0 := by
    intro d hd h0
    have h1 := key d hd d
    rw [pullRatio_self, map_one, map_one, h0, div_zero] at h1
    exact one_ne_zero h1
  constructor
  · rintro ⟨hc, hreg⟩
    obtain ⟨d, hd⟩ : ∃ d, q.1 ∈ i ⁻¹ᵁ chart o n d := by
      have hmem : i q.1 ∈ (⨆ d, chart o n d) := by
        rw [iSup_chart]
        trivial
      obtain ⟨d, hd⟩ := TopologicalSpace.Opens.mem_iSup.mp hmem
      exact ⟨d, hd⟩
    have htd := hne d hd
    have hunit : IsUnit ((X.presheaf.germ _ q.1 hd).hom (pullRatio i (i ⁻¹ᵁ chart o n d) d le_rfl c)) := by
      obtain ⟨y, hy⟩ := RingHom.mem_range.mp (hreg d)
      refine IsUnit.of_mul_eq_one y (hξ.inj q ?_)
      rw [map_mul, map_one, key d hd c, hy]
      field_simp
    have hmem := (X.mem_basicOpen _ q.1 hd).mpr hunit
    rw [basicOpen_pullRatio] at hmem
    exact (TopologicalSpace.Opens.mem_inf.mp hmem).2
  · intro hq
    exact ⟨hne c hq, fun c' => ⟨_, key c hq c'⟩⟩
end PositivityTheory.HtPt.Mf
