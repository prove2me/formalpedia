-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.LocB_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:14:41.525876+00:00
-- url     : https://prove2.me/submissions/55c72f35-ad76-4648-941b-c66ebc48046d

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
theorem _root_.solution (Λ : Submodule (Formalism.MainNotions.S.IntAf I.F I.E) (Fin I.n → I.E ⊗[I.F] Af I.F))
    (a : Af I.F) (ha : a ∈ Formalism.UG.intAd I.F) {v : Fin I.n → I.E ⊗[I.F] Af I.F} (hv : v ∈ Λ) :
    eOf I a • v ∈ Λ := by
  have := Λ.smul_mem (⟨eOf I a, LocB_eOf_mem I a ha⟩ : Formalism.MainNotions.S.IntAf I.F I.E) hv
  exact this
end PI.MassDataKppVolLemmas
