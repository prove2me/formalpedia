-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.int_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:28:37.889646+00:00
-- url     : https://prove2.me/submissions/a869e7e4-4e5d-4b3b-b267-94209995e9c6

import Mathlib
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
import Definitions.hex_f5.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_HermFormShiftedVectorZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {F0}
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution {Λ : Submodule (𝓞 D.host.E) (VS D).V} {c : D.host.E}
    (hc : c ∈ (1 : Submodule (𝓞 D.host.E) D.host.E)) {v : (VS D).V} (hv : v ∈ Λ) : c • v ∈ Λ := by
  obtain ⟨o, rfl⟩ := Submodule.mem_one.1 hc
  rw [algebraMap_smul]
  exact Submodule.smul_mem _ o hv
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
