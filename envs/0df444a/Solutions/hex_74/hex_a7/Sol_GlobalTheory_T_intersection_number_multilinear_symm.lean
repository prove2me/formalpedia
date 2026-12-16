-- Prove2me | solution 1 for GlobalTheory.T.intersection_number_multilinear_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T02:44:41.026478+00:00
-- url     : https://prove2.me/submissions/10173caf-a4cb-460d-90b9-5a9f43fa09b9

import Mathlib
import Definitions.hex_33.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberMultilinearSymm
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_f5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberMultilinearSymmStatement
import Theorems.hex_75.hex_21.Thm_GlobalTheory_AV_AbVar_inter_multilinear_and_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (A : AbVar K) (J : Type) [Fintype J], Fintype.card J = A.dim → (∃ M : MultilinearMap ℤ (fun _ : J => Pic A.X.left) ℤ, ∀ c, M c = inter A c) ∧ ∀ (J' : Type) [Fintype J'] (e : J' ≃ J) (c : J → Pic A.X.left), inter A (c ∘ e) = inter A c := by
  first | (exact @GlobalTheory.AV.AbVar.inter_multilinear_and_symm) | (exact GlobalTheory.AV.AbVar.inter_multilinear_and_symm) | (intros; apply GlobalTheory.AV.AbVar.inter_multilinear_and_symm  <;> assumption)
end _root_.GlobalTheory.T
