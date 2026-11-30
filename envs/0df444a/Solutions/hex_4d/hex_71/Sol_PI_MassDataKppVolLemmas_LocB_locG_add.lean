-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.LocB_locG_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:37:18.329567+00:00
-- url     : https://prove2.me/submissions/2c137b63-e672-40af-a0ee-2653386bbcf8

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_c2.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocLocGLInvVal
import Definitions.hex_a7.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocBEOfNatCast
import Theorems.hex_f8.hex_b4.Thm_PI_MassDataKppVolLemmas_LocB_eOf_add
import Theorems.hex_62.hex_17.Thm_PI_MassDataKppVolLemmas_LocB_eOf_zero
import Theorems.hex_b9.hex_58.Thm_PI_MassDataKppVolLemmas_LocB_fmat
import Theorems.hex_cd.hex_57.Thm_PI_MassDataKppVolLemmas_LocB_ext
import Theorems.hex_1b.hex_79.Thm_PI_MassDataKppVolLemmas_LocB_fmat_mul
import Theorems.hex_ee.hex_46.Thm_PI_MassDataKppVolLemmas_Loc_locM_add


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
theorem _root_.solution (a b : Af I.F) (ha : a * a = a) (hb : b * b = b) (hab : a * b = 0) (x : I.Gf) :
    locG I a x * locG I b x = locG I (a + b) x := by
  have hab2 : (a + b) * (a + b) = a + b := by
    calc (a + b) * (a + b) = a * a + a * b + b * a + b * b := by ring
      _ = a + b := by rw [ha, hb, hab, mul_comm b a, hab]; ring
  have hab' : eOf I a * eOf I b = 0 := by rw [LocB_eOf_mul, hab, LocB_eOf_zero]
  apply LocB_ext
  rw [LocB_fmat_mul, LocB_fmat I a ha, LocB_fmat I b hb, LocB_fmat I (a + b) hab2,
    Loc_locM_add _ _ hab', LocB_eOf_add]
end PI.MassDataKppVolLemmas
