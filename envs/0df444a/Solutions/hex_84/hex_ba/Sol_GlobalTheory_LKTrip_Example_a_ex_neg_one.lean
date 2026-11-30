-- Prove2me | solution 1 for GlobalTheory.LKTrip.Example.a_ex_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:10:25.869844+00:00
-- url     : https://prove2.me/submissions/587977d0-39a3-4b40-9eea-2cfdd84d7c02

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Theorems.hex_6a.hex_0e.Thm_GlobalTheory_LKTrip_Example_sigPos_Hc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct RestrictedProduct
open GlobalTheory GlobalTheory.LKTrip
attribute [instance] HTGroup.fieldF HTGroup.numF HTGroup.cmF HTGroup.ringC HTGroup.algC HTGroup.algQC
  HTGroup.towerC HTGroup.finC HTGroup.centralC HTGroup.simpleC
open GlobalTheory.LKTrip.Example
namespace GlobalTheory.LKTrip.Example
theorem _root_.solution : (ex (-1) (by norm_num)).a = 0 := by
  show Fintype.card {v : InfinitePlace QI // sigPos (herm_Hc (-1)) v.embedding = 1} = 0
  simp [sigPos_Hc]
end GlobalTheory.LKTrip.Example
