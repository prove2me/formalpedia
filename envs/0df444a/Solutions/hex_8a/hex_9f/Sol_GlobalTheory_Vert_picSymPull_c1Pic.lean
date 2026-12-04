-- Prove2me | solution 1 for GlobalTheory.Vert.picSymPull_c1Pic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:28:30.180578+00:00
-- url     : https://prove2.me/submissions/247004d5-708a-4307-b102-274646925b1c

import Mathlib
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Theorems.hex_32.hex_12.Thm_GlobalTheory_Vert_pullback_firstChern

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.Twist GlobalTheory.CechPic
open GlobalTheory GlobalTheory.Vert
variable {X Y Z : Scheme.{0}}
namespace GlobalTheory.Vert
theorem _root_.solution (f : Y ⟶ X) (c : Pic X) :
    picSymPull f (firstChernPic c) = firstChernPic (pull f c) := by
  obtain ⟨L, hL, rfl⟩ := cls_surj c
  exact pullback_firstChern f hL _
end GlobalTheory.Vert
