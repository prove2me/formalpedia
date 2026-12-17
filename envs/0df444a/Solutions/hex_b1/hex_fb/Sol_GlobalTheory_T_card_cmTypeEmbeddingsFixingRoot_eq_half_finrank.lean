-- Prove2me | solution 1 for GlobalTheory.T.card_cmTypeEmbeddingsFixingRoot_eq_half_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:34:30.896831+00:00
-- url     : https://prove2.me/submissions/5b65453e-dcac-4bef-9807-af90efdc9ed6

import Mathlib
import Definitions.hex_cc.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardCmTypeEmbeddingsFixingRootEqHalfFinrank
import Definitions.hex_fe.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointPoly
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardCmTypeEmbeddingsFixingRootEqHalfFinrankStatement
import Theorems.hex_69.hex_e3.Thm_GlobalTheory_CMTypeCard_card_psi_eq_half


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E), Fintype.card (GlobalTheory.AllWt.Psi H) = Module.finrank ℚ E / 2 := by
  first | exact @GlobalTheory.CMTypeCard.card_psi_eq_half | exact GlobalTheory.CMTypeCard.card_psi_eq_half | (intros; apply GlobalTheory.CMTypeCard.card_psi_eq_half <;> assumption)
end _root_.GlobalTheory.T
