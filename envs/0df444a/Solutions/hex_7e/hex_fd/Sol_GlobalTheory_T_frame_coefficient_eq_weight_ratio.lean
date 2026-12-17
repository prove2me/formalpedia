-- Prove2me | solution 1 for GlobalTheory.T.frame_coefficient_eq_weight_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:11:48.032413+00:00
-- url     : https://prove2.me/submissions/635c1ea1-c186-4d62-80f9-6b997ac3f62e

import Mathlib
import Definitions.hex_00.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameCoefficientEqWeightRatio
import Mathlib
import Definitions.hex_51.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramTransformOfCoordinateChangeImports
import Definitions.hex_4c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExpFourClauses
import Definitions.hex_c5.hex_5d.Def_Formalism_LocalToGlobal_ProjectiveLattices_OpenRowsFree
import Definitions.hex_c4.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameCoefficientEqWeightRatioStatement
import Theorems.hex_d0.hex_67.Thm_GlobalTheory_FramePairGram_coef_eq_coW_change
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.FramePairGram
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {j : ℕ} (hj : j ≤ r), X.p0 = r - j → ∀ {x x' : Frame X.Ψ r}, x ∈ X.dom → x' ∈ X.dom → ∀ (τ : X.Ψ), moeb (frameCo X hj x τ) 0 = moeb (frameCo X hj x' τ) 0 → (Matrix.of fun b i : Fin j => coef X x x' τ.1 b i) = (coW X hj x' τ)⁻¹ * coW X hj x τ := by
  first | exact @GlobalTheory.FramePairGram.coef_eq_coW_change | exact GlobalTheory.FramePairGram.coef_eq_coW_change | (intros; apply GlobalTheory.FramePairGram.coef_eq_coW_change <;> assumption)
end _root_.GlobalTheory.T
