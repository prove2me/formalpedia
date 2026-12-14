-- Prove2me | solution 1 for GlobalTheory.T.abelianVariety_dim_le_of_finite_and_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-14T05:58:30.934065+00:00
-- url     : https://prove2.me/submissions/cd1d0673-d2ed-44d5-9e39-2fccd14a259a

import Mathlib
import Definitions.hex_b1.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyDimLeOfFiniteAndOfSurjective
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_f9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyDimLeOfFiniteAndOfSurjectiveStatement
import Theorems.hex_6f.hex_18.Thm_GlobalTheory_AV_DimLe_dim_le
import Theorems.hex_d4.hex_90.Thm_GlobalTheory_FewZeros_dim_le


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
theorem _root_.solution : ∀ (K : Type) [Field K] (A B : AbVar K) (f : A ⟶ B), (IsFinite f.hom.left → A.dim ≤ B.dim) ∧ (Surjective f.hom.left → B.dim ≤ A.dim) := by
  first | exact @GlobalTheory.AV.DimLe.dim_le | exact GlobalTheory.AV.DimLe.dim_le | (intros; apply GlobalTheory.AV.DimLe.dim_le <;> assumption)
end _root_.GlobalTheory.T
