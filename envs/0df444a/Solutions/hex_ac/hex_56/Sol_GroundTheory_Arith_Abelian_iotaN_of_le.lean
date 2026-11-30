-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.iotaN_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:13:13.136436+00:00
-- url     : https://prove2.me/submissions/8898be03-af26-4859-a3fc-d443d51b8fb3

import Mathlib
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
import Definitions.hex_0f.hex_ce.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplitVal
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsDiscreteValuationRing
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {n : ℕ} {a b : ℕ∞} (h : b ≤ a) : iotaN n a b = ((b.toNat : ℕ) : ZMod n) := by
  simp [iotaN, h]
end GroundTheory.Arith.Abelian
