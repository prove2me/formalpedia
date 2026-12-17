-- Prove2me | solution 1 for GlobalTheory.TChart.Taut.t_mem_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:15:17.741114+00:00
-- url     : https://prove2.me/submissions/1244f14f-5358-4452-888a-724932c75f25

import Mathlib
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_9e.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsComplAtPowerSeriesC
import Theorems.hex_e6.hex_e0.Thm_GlobalTheory_TChart_Taut_s_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing
open GlobalTheory GlobalTheory.TChart
variable {o : Type} [CommRing o] {ζ : o} {g n : ℕ} {φ : GlobalTheory.LocM.InvFun ℤ}
namespace GlobalTheory.TChart
namespace Taut
theorem _root_.solution (C : Taut ζ g n φ) (k : Fin C.m) : C.t k ∈ maximalIdeal C.R ∧ C.t k ≠ 0 :=
  ⟨C.bd k, C.s_ne_zero (.inl k)⟩
end Taut
end GlobalTheory.TChart
