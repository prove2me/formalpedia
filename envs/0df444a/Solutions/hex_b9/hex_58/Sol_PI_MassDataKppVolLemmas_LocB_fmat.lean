-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.LocB_fmat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:05:06.118176+00:00
-- url     : https://prove2.me/submissions/3a5f06c5-794d-4755-8f71-6b87f1bb3698

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_c2.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocLocGLInvVal
import Definitions.hex_a7.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocBEOfNatCast
import Theorems.hex_ac.hex_d5.Thm_PI_MassDataKppVolLemmas_Loc_locGL_val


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
theorem _root_.solution (a : Af I.F) (ha : a * a = a) (x : I.Gf) :
    I.fmat (locG I a x) = locM (eOf I a) (I.fmat x) := by
  rw [locG, dif_pos ha]
  exact Loc_locGL_val _ _ _
end PI.MassDataKppVolLemmas
