-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.v_x_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:28:17.566955+00:00
-- url     : https://prove2.me/submissions/9454ddce-93b7-4bd7-84d2-a5d4a81fc5ed

import Mathlib
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
import Definitions.hex_0f.hex_ce.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplitVal
import Theorems.hex_84.hex_eb.Thm_GroundTheory_Arith_Abelian_v_mul_unit_left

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
variable {e q : 𝒪}
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {x y : 𝒪} (he : IsUnit e) :
    min (v y) (v (y + e * x)) ≤ v x ∧ (v y ≠ v (y + e * x) → v x = min (v y) (v (y + e * x))) := by
  have hx : v x = v ((y + e * x) + -y) := by
    rw [show (y + e * x) + -y = e * x by ring, v_mul_unit_left he]
  refine ⟨?_, fun hne => ?_⟩
  · rw [hx, min_comm]
    have := AddValuation.map_add (addVal 𝒪) (y + e * x) (-y)
    rwa [AddValuation.map_neg] at this
  · rw [hx, AddValuation.map_add_of_distinct_val _ (by rwa [AddValuation.map_neg, ne_comm]),
      AddValuation.map_neg, min_comm]
end GroundTheory.Arith.Abelian
