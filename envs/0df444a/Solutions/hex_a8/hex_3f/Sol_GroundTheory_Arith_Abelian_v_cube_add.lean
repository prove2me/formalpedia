-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.v_cube_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:19:37.589128+00:00
-- url     : https://prove2.me/submissions/ae2987df-a48a-4919-a12d-4b0df7fc431a

import Mathlib
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
import Definitions.hex_0f.hex_ce.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplitVal
import Theorems.hex_79.hex_6e.Thm_GroundTheory_Arith_Abelian_v_cube

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsDiscreteValuationRing
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] {π : 𝒪}
  (hπ : Irreducible π)
local notation "v" => addVal 𝒪
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (z q : 𝒪) :
    (3 * v z < v q → v (z ^ 3 + q) = 3 * v z) ∧ (v q < 3 * v z → v (z ^ 3 + q) = v q) ∧
      (3 * v z = v q → v q ≤ v (z ^ 3 + q)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [AddValuation.map_add_eq_of_lt_left _ (by rwa [v_cube]), v_cube]
  · rw [AddValuation.map_add_eq_of_lt_right _ (by rwa [v_cube])]
  · have := AddValuation.map_add (addVal 𝒪) (z ^ 3) q
    rwa [v_cube, h, min_self] at this
end GroundTheory.Arith.Abelian
