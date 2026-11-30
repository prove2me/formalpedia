-- Prove2me | solution 1 for GlobalTheory.LKTrip.Example.sigPos_Hc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:55:56.298074+00:00
-- url     : https://prove2.me/submissions/5ace2db2-92e7-44ee-8dba-69b72cb4b13e

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI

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
theorem _root_.solution (c : ℚ) (τ : QI →+* ℂ) : sigPos (herm_Hc c) τ = if 0 < c then 1 else 0 := by
  unfold sigPos
  simp only [eig_Hc]
  split_ifs with h
  · have h' : (0 : ℝ) < c := by exact_mod_cast h
    simp [h']
  · have h' : ¬ (0 : ℝ) < c := by exact_mod_cast h
    simp [h']
end GlobalTheory.LKTrip.Example
