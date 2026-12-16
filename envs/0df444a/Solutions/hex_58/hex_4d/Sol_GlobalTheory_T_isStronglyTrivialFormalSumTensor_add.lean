-- Prove2me | solution 1 for GlobalTheory.T.isStronglyTrivialFormalSumTensor_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:19:40.307332+00:00
-- url     : https://prove2.me/submissions/71ac6f33-10b8-4479-b55a-fe2e1d20f044

import Mathlib
import Definitions.hex_e7.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStronglyTrivialFormalSumTensorAdd
import Mathlib
import Definitions.hex_cc.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosVec
import Definitions.hex_3a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStronglyTrivialFormalSumTensorAddStatement
import Theorems.hex_01.hex_41.Thm_GlobalTheory_Biadditive_triv_add
import Theorems.hex_7b.hex_4a.Thm_GlobalTheory_TensBal_triv_add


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (D D' : DegPre R) {r : ℕ} (W : Matrix (Fin r) (Fin r) ℤ) (T : Tens D D' W) (c c' : GlobalTheory.TensBal.Vec r →₀ ℤ), GlobalTheory.TensBal.Triv T c → GlobalTheory.TensBal.Triv T c' → GlobalTheory.TensBal.Triv T (c + c') := by
  first | exact @GlobalTheory.TensBal.triv_add | exact GlobalTheory.TensBal.triv_add | (intros; apply GlobalTheory.TensBal.triv_add <;> assumption)
end _root_.GlobalTheory.T
