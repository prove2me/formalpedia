-- Prove2me | solution 1 for Nikodym.LowerBound.finiteRingKrullDim
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:33:45.909546+00:00
-- url     : https://prove2.me/submissions/2cfcf80c-1bf5-4c3a-b8fd-fab70cdb7a96

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Theorems.hex_d5.hex_50.Thm_Nikodym_LowerBound_exists_ringKrullDim_eq_natCast

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K] {A : Type*} [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.FiniteType K A]
include K
namespace Nikodym.LowerBound
theorem _root_.solution : FiniteRingKrullDim A := by
  obtain ⟨n, hn⟩ := exists_ringKrullDim_eq_natCast K (A := A)
  rw [finiteRingKrullDim_iff_ne_bot_and_top, hn, ← WithBot.coe_natCast, ← WithBot.coe_top]
  exact ⟨WithBot.coe_ne_bot, fun h ↦ ENat.coe_ne_top n (WithBot.coe_inj.mp h)⟩
end Nikodym.LowerBound
