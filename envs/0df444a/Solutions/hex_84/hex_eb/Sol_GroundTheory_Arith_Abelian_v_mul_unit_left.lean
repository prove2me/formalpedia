-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.v_mul_unit_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:19:13.604225+00:00
-- url     : https://prove2.me/submissions/69691f66-2618-488c-91ab-ce462e405ed6

import Mathlib
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
import Definitions.hex_0f.hex_ce.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplitVal
import Theorems.hex_71.hex_7a.Thm_GroundTheory_Arith_Abelian_v_unit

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
theorem _root_.solution {u a : 𝒪} (hu : IsUnit u) : v (u * a) = v a := by
  rw [addVal_mul, v_unit hu, zero_add]
end GroundTheory.Arith.Abelian
