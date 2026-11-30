-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.isMaximal_of_mem_nfT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:06:16.239475+00:00
-- url     : https://prove2.me/submissions/f70c6b3a-e677-493b-bced-64dc1831299a

import Mathlib
import Definitions.hex_3f.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_MassConstUniqueOne
import Definitions.hex_f7.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_AbsNormSpanNatCast
import Theorems.hex_2f.hex_0d.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_mem_nfT_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
open Formalism.HermitianLattices.Ext.L3
variable {F : Type} [Field F] [NumberField F]
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution {T : ℕ} (hT : 0 < T) {P : Ideal (𝓞 F)} (h : P ∈ nfT F T) :
    P.IsMaximal := by
  obtain ⟨hP, hm⟩ := (mem_nfT_iff hT P).1 h
  refine hP.isMaximal ?_
  rintro rfl
  rw [Ideal.mem_bot] at hm
  exact (Nat.cast_ne_zero.2 hT.ne') hm
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
