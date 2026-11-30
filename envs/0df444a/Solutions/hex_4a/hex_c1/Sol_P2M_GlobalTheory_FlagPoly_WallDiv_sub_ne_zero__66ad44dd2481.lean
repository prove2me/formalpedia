-- Prove2me | solution 1 for P2M_GlobalTheory_FlagPoly_WallDiv_sub_ne_zero__66ad44dd2481
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:39:46.507091+00:00
-- url     : https://prove2.me/submissions/10cef103-70c4-4cd1-b9b0-ed2c2cdcd41d

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XSubXDvdOfVanishOnOpenHyperplane
import Definitions.hex_57.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnWallsDivisible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.WallDiv
variable {σ : Type} [DecidableEq σ]
namespace GlobalTheory.FlagPoly.WallDiv
theorem _root_.solution {a b : σ} (hab : a ≠ b) : (X a - X b : MvPolynomial σ ℝ) ≠ 0 := by
  rw [sub_ne_zero]; exact fun h => hab (X_injective h)
end GlobalTheory.FlagPoly.WallDiv
