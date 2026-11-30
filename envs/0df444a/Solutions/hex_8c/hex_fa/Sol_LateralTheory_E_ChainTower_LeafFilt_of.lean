-- Prove2me | solution 1 for LateralTheory.E.ChainTower.LeafFilt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:18:34.166256+00:00
-- url     : https://prove2.me/submissions/0d2eb59f-cd5a-43f2-bf20-050ac67a28b7

import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafLevelPf
import Definitions.hex_18.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_LeafRelPf
import Definitions.hex_a5.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_ChainTower
import Theorems.hex_1d.hex_80.Thm_LateralTheory_E_ChainTower_tower_body

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.E.LeafRelPf
open LateralTheory LateralTheory.E LateralTheory.E.ChainTower
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
namespace LateralTheory.E.ChainTower
theorem _root_.solution : LateralTheory.E.LeafLevelPf.LeafFilt :=
  fun _ R _ F c _ _ f h n hn => tower_body R F c f h n hn
end LateralTheory.E.ChainTower
