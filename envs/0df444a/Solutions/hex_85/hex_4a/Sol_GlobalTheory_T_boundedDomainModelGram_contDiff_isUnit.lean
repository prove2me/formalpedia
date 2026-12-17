-- Prove2me | solution 1 for GlobalTheory.T.boundedDomainModelGram_contDiff_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:09:42.694894+00:00
-- url     : https://prove2.me/submissions/8a2f11bb-5b39-4ce5-8da6-181a138c0d18

import Mathlib
import Definitions.hex_b8.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundedDomainModelGramContDiffIsUnit
import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_33.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundedDomainModelGramContDiffIsUnitStatement
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_e1.hex_7d.Thm_GlobalTheory_PointChern_modelGram_smooth_isUnit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open GlobalTheory.PointChern Filter Topology
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) {n : ℕ} (ix : Fin n ≃ GlobalTheory.AllWt.Psi H × Fin Dw.p × Fin Dw.q) (w : ReciprocityTheory.L2DbarEstimates.V n), InDom (coordOf ix w) → ∀ τ, MContDiffAt 2 (fun u => modelGram H Dw (coordOf ix u) τ) w ∧ IsUnit (modelGram H Dw (coordOf ix w) τ).det := by
  first | exact @GlobalTheory.PointChern.modelGram_smooth_isUnit | exact GlobalTheory.PointChern.modelGram_smooth_isUnit | (intros; apply GlobalTheory.PointChern.modelGram_smooth_isUnit <;> assumption)
end _root_.GlobalTheory.T
