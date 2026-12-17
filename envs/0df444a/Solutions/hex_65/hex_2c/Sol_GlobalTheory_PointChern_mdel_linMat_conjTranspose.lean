-- Prove2me | solution 1 for GlobalTheory.PointChern.mdel_linMat_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:07:20.953803+00:00
-- url     : https://prove2.me/submissions/c079417e-e158-4040-a177-e696e7aaed5b

import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_90.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernCurvatureModelGramConjMulTransposeInv
import Theorems.hex_b3.hex_23.Thm_GlobalTheory_PointChern_mdbar_linMat
import Theorems.hex_61.hex_8e.Thm_GlobalTheory_HermFrame_mdel_conjTranspose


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
open scoped ComplexOrder
open GlobalTheory GlobalTheory.PointChern
open GlobalTheory.HermFrame Matrix
variable {n p q : ℕ} (Z : ReciprocityTheory.L2DbarEstimates.V n →ₗ[ℂ] Matrix (Fin p) (Fin q) ℂ)
namespace GlobalTheory.PointChern
theorem _root_.solution (x ξ : ReciprocityTheory.L2DbarEstimates.V n) :
    mdel (fun u => (Z u)ᴴ) x ξ = 0 := by
  rw [mdel_conjTranspose, mdbar_linMat, conjTranspose_zero]
end GlobalTheory.PointChern
