-- Prove2me | solution 1 for SheetDecomposition.ChartForm.genMap_germ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:23:25.907959+00:00
-- url     : https://prove2.me/submissions/461fd036-9d45-4719-9faa-2b67358cef9d

import Definitions.hex_3a.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUnique
import Definitions.hex_e0.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeetsForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition SheetDecomposition.ChartForm
open AlgebraicGeometry CategoryTheory MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TiePoints
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace SheetDecomposition.ChartForm
theorem _root_.solution (V : X.Opens) (f : Γ(X, V)) (p : Cpt ξ) (hp : p.1 ∈ V) (hg : genPt ξ ∈ V) :
    genMap ξ p (X.presheaf.germ V p.1 hp f) = (Scheme.stalkClosedPointTo ξ).hom (X.presheaf.germ V (genPt ξ) hg f) := by
  rw [← X.presheaf.germ_stalkSpecializes hp p.2]
  rfl
end SheetDecomposition.ChartForm
