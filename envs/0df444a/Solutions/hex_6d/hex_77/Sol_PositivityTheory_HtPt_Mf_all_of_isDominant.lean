-- Prove2me | solution 1 for PositivityTheory.HtPt.Mf.all_of_isDominant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:27:52.142755+00:00
-- url     : https://prove2.me/submissions/d659715c-cb78-425b-8587-3401cd2c6b6d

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
namespace PositivityTheory.HtPt.Mf
theorem _root_.solution (ξ : Sp Ω ⟶ X) [IsDominant ξ] (q : X) : GlobalTheory.CompanionTheory.Ar.genPt ξ ⤳ q := by
  rw [specializes_iff_mem_closure]
  have hr : Set.range ξ.base = {GlobalTheory.CompanionTheory.Ar.genPt ξ} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      rw [Set.mem_singleton_iff, Subsingleton.elim x (IsLocalRing.closedPoint Ω)]
      rfl
    · rintro rfl
      exact ⟨_, rfl⟩
  rw [← hr, (Scheme.Hom.denseRange ξ).closure_range]
  trivial
end PositivityTheory.HtPt.Mf
