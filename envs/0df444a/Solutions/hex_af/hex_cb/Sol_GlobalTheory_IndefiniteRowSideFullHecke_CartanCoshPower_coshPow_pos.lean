-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower.coshPow_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:29:05.094835+00:00
-- url     : https://prove2.me/submissions/24274fd2-5edb-4e32-b8b4-af79daf15544

import Mathlib
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_50.hex_80.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_CartanCoshPower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower
open MeasureTheory Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
namespace GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower
theorem _root_.solution {p q : ℕ} (c : ℝ) (g : UpqT p q) : 0 < coshPow c g :=
  Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos (Real.cosh_pos _) _
end GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower
