-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.LocB_InMod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:19:47.348857+00:00
-- url     : https://prove2.me/submissions/254e3b87-8484-4016-8424-caf24e938b29

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_c2.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocLocGLInvVal
import Definitions.hex_a7.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocBEOfNatCast
import Theorems.hex_9e.hex_97.Thm_PI_MassDataKppVolLemmas_LocB_eOf_mem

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
theorem _root_.solution (m : ℕ) (S : Set (VA I)) (a : Af I.F) (hi : a ∈ Formalism.UG.intAd I.F) (v : VA I)
    (hv : InMod I m S v) : InMod I m S (eOf I a • v) := by
  have hv' : v ∈ Submodule.span (Formalism.MainNotions.S.IntAf I.F I.E) S ⊔ mL I m := hv
  have := (Submodule.span (Formalism.MainNotions.S.IntAf I.F I.E) S ⊔ mL I m).smul_mem
    (⟨eOf I a, LocB_eOf_mem I a hi⟩ : Formalism.MainNotions.S.IntAf I.F I.E) hv'
  exact this
end PI.MassDataKppVolLemmas
