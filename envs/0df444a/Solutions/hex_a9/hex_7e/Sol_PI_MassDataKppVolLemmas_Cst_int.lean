-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.Cst_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:32:31.731677+00:00
-- url     : https://prove2.me/submissions/24a21754-4de1-4ba7-b46b-727fd8078872

import Mathlib
import Definitions.hex_6b.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CompPiVLocGSame
import Definitions.hex_a3.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CstNatCastApply
import Theorems.hex_37.hex_e6.Thm_PI_MassDataKppVolLemmas_Cst_apply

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
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.TypedSets NumberField IsDedekindDomain
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst)
namespace PI.MassDataKppVolLemmas
theorem _root_.solution (g1 g2 : ℕ) : cElt I g1 g2 ∈ Formalism.UG.intAd I.F := by
  classical
  intro v
  show cElt I g1 g2 v ∈ _
  rw [Cst_apply]
  split_ifs with h
  · exact zero_mem _
  · exact Cst_inv_int I v _ (Cst_not_mem I g1 g2 v h)
end PI.MassDataKppVolLemmas
