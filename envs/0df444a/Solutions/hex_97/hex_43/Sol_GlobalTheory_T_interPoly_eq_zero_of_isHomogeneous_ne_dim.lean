-- Prove2me | solution 1 for GlobalTheory.T.interPoly_eq_zero_of_isHomogeneous_ne_dim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:10:54.563365+00:00
-- url     : https://prove2.me/submissions/7dee54bf-60f7-47f1-9b98-f22aa08147cd

import Mathlib
import Definitions.hex_78.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterPolyEqZeroOfIsHomogeneousNeDim
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterPolyEqZeroOfIsHomogeneousNeDimStatement
import Theorems.hex_d4.hex_0c.Thm_GlobalTheory_ProjVar_Var_interPoly_eq_zero_of_isHomogeneous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] (Y : Var F) (κ : Type) (gr : κ → Y.Dv) (k : ℕ) (P : MvPolynomial κ ℝ), P.IsHomogeneous k → k ≠ Y.dim → Y.interPoly gr P = 0 := by
  first | exact @GlobalTheory.ProjVar.Var.interPoly_eq_zero_of_isHomogeneous | exact GlobalTheory.ProjVar.Var.interPoly_eq_zero_of_isHomogeneous | (intros; apply GlobalTheory.ProjVar.Var.interPoly_eq_zero_of_isHomogeneous <;> assumption)
end _root_.GlobalTheory.T
