-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.LocB_locG_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:37:21.192761+00:00
-- url     : https://prove2.me/submissions/34ecfa7a-956d-482b-80cf-f2df0a88a5f5

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_c2.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocLocGLInvVal
import Definitions.hex_a7.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocBEOfNatCast
import Theorems.hex_b9.hex_58.Thm_PI_MassDataKppVolLemmas_LocB_fmat
import Theorems.hex_cd.hex_57.Thm_PI_MassDataKppVolLemmas_LocB_ext
import Theorems.hex_1b.hex_79.Thm_PI_MassDataKppVolLemmas_LocB_fmat_mul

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
theorem _root_.solution (a : Af I.F) (ha : a * a = a) (x y : I.Gf) :
    locG I a (x * y) = locG I a x * locG I a y := by
  apply LocB_ext
  rw [LocB_fmat_mul, LocB_fmat I a ha, LocB_fmat I a ha, LocB_fmat I a ha, LocB_fmat_mul]
  exact Loc_locM_mul _ (LocB_eOf_idem I a ha) _ _
end PI.MassDataKppVolLemmas
