-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.LocB_eOf_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:14:01.021314+00:00
-- url     : https://prove2.me/submissions/da4b75c4-2c5f-406d-a2bc-6ba0d371f638

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_c2.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocLocGLInvVal
import Definitions.hex_a7.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocBEOfNatCast
import Theorems.hex_f8.hex_b4.Thm_PI_MassDataKppVolLemmas_LocB_eOf_add
import Theorems.hex_69.hex_7b.Thm_PI_MassDataKppVolLemmas_LocB_eOf_one
import Theorems.hex_62.hex_17.Thm_PI_MassDataKppVolLemmas_LocB_eOf_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField
open Formalism.MainNotions.S (AutInst)
open Formalism.L2.SG.HidaSetting
variable (I : AutInst)
namespace PI.MassDataKppVolLemmas
theorem _root_.solution (m : ℕ) : eOf I (m : Af I.F) = (m : I.E ⊗[I.F] Af I.F) := by
  induction m with
  | zero => rw [Nat.cast_zero, LocB_eOf_zero, Nat.cast_zero]
  | succ m ih => rw [Nat.cast_succ, ← LocB_eOf_add, ih, LocB_eOf_one, Nat.cast_succ]
end PI.MassDataKppVolLemmas
