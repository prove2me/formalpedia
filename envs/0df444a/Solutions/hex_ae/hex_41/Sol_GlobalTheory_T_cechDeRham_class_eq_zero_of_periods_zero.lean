-- Prove2me | solution 1 for GlobalTheory.T.cechDeRham_class_eq_zero_of_periods_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:15:27.634258+00:00
-- url     : https://prove2.me/submissions/56510d40-023f-45b6-8a68-61e641bbdfa5

import Mathlib
import Definitions.hex_a8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechDeRhamClassEqZeroOfPeriodsZero
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_fe.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechDeRhamClassEqZeroOfPeriodsZeroStatement
import Theorems.hex_e6.hex_06.Thm_GlobalTheory_CechPer_eq_zero_of_isPer_zero
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex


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
theorem _root_.solution : ∀ (A : Over (Sp ℂ)) [GrpObj A] (g : ℕ) (L : LB A.left) (u : HolUnif A L g), IsAbelianScheme A → ∀ x, IsPer u.ex u.Λ x 0 → x = 0 := by
  first | exact @GlobalTheory.CechPer.eq_zero_of_isPer_zero | exact GlobalTheory.CechPer.eq_zero_of_isPer_zero | (intros; apply GlobalTheory.CechPer.eq_zero_of_isPer_zero <;> assumption)
end _root_.GlobalTheory.T
