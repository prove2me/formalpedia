-- Prove2me | solution 1 for GlobalTheory.T.eq_zero_of_val_eq_zero_abelian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:30:44.642097+00:00
-- url     : https://prove2.me/submissions/506f97c7-ee3f-4e94-aa2a-f569912f7fdb

import Mathlib
import Definitions.hex_74.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfValEqZero
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfValEqZeroStatement
import Theorems.hex_35.hex_97.Thm_GlobalTheory_ValInj_eq_zero_of_val_eq_zero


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
theorem _root_.solution : ∀ (A : Over (Sp ℂ)) [GrpObj A] (g : ℕ) (L : LB A.left) (u : HolUnif A L g), IsAbelianScheme A → ∀ (U : A.left.Opens) (b : Γ(A.left, U)), (∀ z ∈ pre u.ex U, val u.ex U b z = 0) → b = 0 := by
  first | exact @GlobalTheory.ValInj.eq_zero_of_val_eq_zero | exact GlobalTheory.ValInj.eq_zero_of_val_eq_zero | (intros; apply GlobalTheory.ValInj.eq_zero_of_val_eq_zero <;> assumption)
end _root_.GlobalTheory.T
