-- Prove2me | solution 1 for ReciprocityTheory.Coh.shift_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T15:45:32.126923+00:00
-- url     : https://prove2.me/submissions/901b437b-0f04-4db5-a0f2-355f76d55d8d

import Definitions.hex_9a.hex_52.Def_ReciprocityTheory_GroupCohomology_CardLenStatement
import Definitions.hex_52.hex_e7.Def_ReciprocityTheory_GroupCohomology_DEqZeroOfMemB
import Definitions.hex_3b.hex_e4.Def_ReciprocityTheory_GroupCohomology_ConnNatHolds
import Definitions.hex_00.hex_06.Def_ReciprocityTheory_GroupCohomology_PairHomFCoeOfId
import Definitions.hex_fa.hex_a0.Def_ReciprocityTheory_GroupCohomology_Shapiro
import Definitions.hex_dc.hex_12.Def_ReciprocityTheory_GroupCohomology_ShiftA
import Definitions.hex_60.hex_3f.Def_ReciprocityTheory_GroupCohomology_KilledHolds
import Theorems.hex_a0.hex_00.Thm_ReciprocityTheory_Coh_KernelCokernelKilling_shQ_tors
import Theorems.hex_2d.hex_21.Thm_ReciprocityTheory_Coh_KernelCokernelKilling_shift_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Coh
open ReciprocityTheory.Gal Cx Function
noncomputable section
universe u
open KernelCokernelKilling
namespace ReciprocityTheory.Coh
theorem _root_.solution : ShiftStatement.{u} := by
  intro R _ G _ _ _ _ N hN M _ hM n hn
  induction n, hn using Nat.le_induction generalizing M with
  | base => exact hN M hM
  | succ n hNn ih =>
    exact KernelCokernelKilling.shift_step M n (ih (KernelCokernelKilling.shQ M) (KernelCokernelKilling.shQ_tors M hM))
end ReciprocityTheory.Coh
