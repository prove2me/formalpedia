-- Prove2me | solution 1 for GlobalTheory.T.tensorDegeneration_tauBalanced_of_adjointIntMatrices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:32:47.805638+00:00
-- url     : https://prove2.me/submissions/46887ea4-866f-4132-b906-6a49edbb7cdc

import Mathlib
import Definitions.hex_2f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDegenerationTauBalancedOfAdjointIntMatrice
import Mathlib
import Definitions.hex_a2.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomOfMulComp
import Definitions.hex_d7.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDegenerationTauBalancedOfAdjointIntMatriceStatement
import Theorems.hex_3c.hex_a3.Thm_GlobalTheory_TensBal_tauBal_tens


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (D D' : DegData R I) {r : ℕ} (W : Matrix (Fin r) (Fin r) ℤ) (T : Tens D.toPre D'.toPre W) (A A' : Matrix (Fin r) (Fin r) ℤ), A.transpose * (W + W.transpose) = (W + W.transpose) * A' → D'.toPre.TauBal (GlobalTheory.TensAct.matAct T A) (GlobalTheory.TensAct.matAct T A') (GlobalTheory.TensAct.latAct T A) (GlobalTheory.TensAct.latAct T A') := by
  first | exact @GlobalTheory.TensBal.tauBal_tens | exact GlobalTheory.TensBal.tauBal_tens | (intros; apply GlobalTheory.TensBal.tauBal_tens <;> assumption)
end _root_.GlobalTheory.T
