-- Prove2me | solution 2 for GroundTheory.Arith.Abelian.v_cube
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:13:56.726378+00:00
-- url     : https://prove2.me/submissions/cfee1ab6-66fb-4a7d-992a-27a5cb63c12c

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
theorem solution (a : 𝒪) : v (a ^ 3) = 3 * v a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
