-- Prove2me | solution 1 for GlobalTheory.T.exists_framedComplexPoint_of_eigenFrame_off_boundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:01:33.469858+00:00
-- url     : https://prove2.me/submissions/4d2e40a5-b826-444c-ab5c-0d9fcb6ed94a

import Mathlib
import Definitions.hex_51.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedComplexPointOfEigenFrameOffBoundary
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_35.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformizedFamilyChartIndex
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedComplexPointOfEigenFrameOffBoundaryStatement
import Theorems.hex_7b.hex_a6.Thm_GlobalTheory_ShFam_exists_frPt_cxPt_of_eigFrame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory.ArcQ
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : Model Xo c β) (σ : c.F →+* ℂ) (y : CxPts (genStr Z) σ), ¬ LiesIn y (genBd Z) → ∀ f : EigFrame Z σ (y.1 ≫ genι Z), ∃ q : FrPt Xo c (CAt σ), cxPt Z q = y ∧ ∀ τ k, ∃ w : Sp (DualNumber ℂ) ⟶ Z.oF.t.G.left, w ≫ Z.m0.toSABMap.φ = q.u τ k ∧ w ≫ Z.m.φ = f.v τ k := by
  first | exact @GlobalTheory.ShFam.exists_frPt_cxPt_of_eigFrame | exact GlobalTheory.ShFam.exists_frPt_cxPt_of_eigFrame | (intros; apply GlobalTheory.ShFam.exists_frPt_cxPt_of_eigFrame <;> assumption)
end _root_.GlobalTheory.T
