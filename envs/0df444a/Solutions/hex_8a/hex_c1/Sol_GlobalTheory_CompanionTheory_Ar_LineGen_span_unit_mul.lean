-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LineGen.span_unit_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:34:47.905031+00:00
-- url     : https://prove2.me/submissions/b93fd494-a83a-4cf6-a00f-6dc4b43c3050

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_71.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PieceLocalizationAtElementStatement
import Definitions.hex_36.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundleGlobalGenerators
import Theorems.hex_e4.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_LineGen_mem_span_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LineGen
open GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.LineGen
theorem _root_.solution {q : Cpt ξ} {a : Ω} (ha : unitAt ξ q a) (b : Ω) :
    Submodule.span (regAt ξ q) {a * b} = Submodule.span (regAt ξ q) {b} := by
  apply le_antisymm
  · rw [Submodule.span_singleton_le_iff_mem]
    exact mem_span_iff.2 ⟨a, ha.2.1, rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    refine mem_span_iff.2 ⟨a⁻¹, ha.2.2, ?_⟩
    have := ha.1
    field_simp
end GlobalTheory.CompanionTheory.Ar.LineGen
