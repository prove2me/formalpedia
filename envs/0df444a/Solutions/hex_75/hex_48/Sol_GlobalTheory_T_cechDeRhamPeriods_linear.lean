-- Prove2me | solution 1 for GlobalTheory.T.cechDeRhamPeriods_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:27:27.484122+00:00
-- url     : https://prove2.me/submissions/5beb0ac5-a145-4cec-b926-d7d230b59615

import Mathlib
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechDeRhamPeriodsLinear
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_48.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechDeRhamPeriodsLinearStatement
import Theorems.hex_b4.hex_dc.Thm_GlobalTheory_CechPer_periods_linear


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Over (Sp ℂ)) [GrpObj A] (g : ℕ) (L : LB A.left) (u : HolUnif A L g), (∀ x y q q', IsPer u.ex u.Λ x q → IsPer u.ex u.Λ y q' → IsPer u.ex u.Λ (x + y) (q + q') ∧ IsPer u.ex u.Λ (x - y) (q - q')) ∧ ∀ (a : ℂ) x q, IsPer u.ex u.Λ x q → IsPer u.ex u.Λ (a • x) (a • q) := by
  first | exact @GlobalTheory.CechPer.periods_linear | exact GlobalTheory.CechPer.periods_linear | (intros; apply GlobalTheory.CechPer.periods_linear <;> assumption)
end _root_.GlobalTheory.T
