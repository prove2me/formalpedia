-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.LocB_eOf_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:05:26.723172+00:00
-- url     : https://prove2.me/submissions/64b454a6-171d-4469-83c8-62c476a93305

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_c2.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocLocGLInvVal
import Definitions.hex_a7.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocBEOfNatCast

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
theorem _root_.solution (a : Af I.F) (ha : a ∈ Formalism.UG.intAd I.F) : eOf I a ∈ Formalism.MainNotions.S.IntAf I.F I.E := by
  show eOf I a ∈ Formalism.UG.tensInt (F := I.F) (Af I.F) (Formalism.UG.intOE I.E) (Formalism.UG.intAd I.F)
  exact Subring.subset_closure (Or.inr ⟨⟨a, ha⟩, rfl⟩)
end PI.MassDataKppVolLemmas
