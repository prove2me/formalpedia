-- Prove2me | solution 1 for GlobalTheory.T.riemann_form_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:15:42.978673+00:00
-- url     : https://prove2.me/submissions/b625b98e-cc0a-4445-aa32-4b52b5d4b260

import Mathlib
import Definitions.hex_58.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannFormClosed
import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_9a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannFormClosedStatement
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_b9.hex_31.Thm_GlobalTheory_FlatClosed_closed_of_eq_riem
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat om0 dflat herm)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm (IsRegVar hermMat eval₂ bas IsType IsReal Alt delAt dbarAt)
open GlobalTheory.ConjChart (conjCoord conjPts conjChart)
open GlobalTheory GlobalTheory.TorsionForm
open scoped ContDiff Real CategoryTheory.Obj ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n g : ℕ) (X : V n → Fl g) (α : V n → Alt n) (v : V n), ContDiffAt ℝ ∞ X v → (∀ᶠ u in 𝓝 v, IsType 1 1 (α u) ∧ ∀ ξ ζ : V n, eval₂ (α u) ξ ζ = (GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.riem (fderiv ℝ X u ξ) (fderiv ℝ X u ζ) : ℝ)) → delAt α v = 0 ∧ dbarAt α v = 0 := by
  first | exact @GlobalTheory.FlatClosed.closed_of_eq_riem | exact GlobalTheory.FlatClosed.closed_of_eq_riem | (intros; apply GlobalTheory.FlatClosed.closed_of_eq_riem <;> assumption)
end _root_.GlobalTheory.T
