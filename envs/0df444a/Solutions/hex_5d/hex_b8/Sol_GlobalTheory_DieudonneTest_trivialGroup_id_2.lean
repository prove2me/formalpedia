-- Prove2me | solution 2 for GlobalTheory.DieudonneTest.trivialGroup_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:14:23.359482+00:00
-- url     : https://prove2.me/submissions/c473119b-8076-4ad2-9905-690bdec33c0c

import Mathlib
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_1d.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SettingInhabited_bf38ba281c486211
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WittVector Ideal CategoryTheory Opposite Function
open GlobalTheory GlobalTheory.DieudonneTest
open PDivGroup Sandwich Dieudonne
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
theorem solution : 𝟙 (trivialGroup : PDivGroup p O) = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
