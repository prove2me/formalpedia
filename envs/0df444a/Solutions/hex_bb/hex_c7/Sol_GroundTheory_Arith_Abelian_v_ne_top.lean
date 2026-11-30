-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.v_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:10:10.18413+00:00
-- url     : https://prove2.me/submissions/a017dc99-e4fe-4a05-aa29-4049f4db5d04

import Mathlib
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
import Definitions.hex_0f.hex_ce.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplitVal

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
theorem _root_.solution {a : 𝒪} (ha : a ≠ 0) : v a ≠ ⊤ := fun h => ha (addVal_eq_top_iff.1 h)
end GroundTheory.Arith.Abelian
