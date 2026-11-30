-- Prove2me | solution 1 for GlobalTheory.ZH.Regular.val_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:43:50.67171+00:00
-- url     : https://prove2.me/submissions/fc9db359-44ea-4dea-b307-32551b5a169f

import Mathlib
import Definitions.hex_a6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsReducedCombination
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_18.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ComparisonFunctionRegular

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.ZH.Regular
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
variable {M : RatModel o Ω} {K : Type} [Field K] {y : Sp K ⟶ M.Z} {z : M.Z}
namespace GlobalTheory.ZH.Regular
theorem _root_.solution (h : ∀ w, y w ⤳ z) {I : Type} (s : Finset I) {a : I → Ω} (ha : ∀ i, a i ∈ M.O z) :
    M.val y (∏ i ∈ s, a i) = ∏ i ∈ s, M.val y (a i) := by
  have := map_prod (RatModel.valHomOf y z h) (fun i => ⟨a i, ha i⟩) s
  rw [RatModel.valHomOf_apply, SubmonoidClass.coe_finset_prod] at this
  exact this
end GlobalTheory.ZH.Regular
