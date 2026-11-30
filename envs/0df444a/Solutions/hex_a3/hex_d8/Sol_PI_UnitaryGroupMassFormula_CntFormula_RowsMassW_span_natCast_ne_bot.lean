-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.span_natCast_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:32:50.988059+00:00
-- url     : https://prove2.me/submissions/c1971d2c-5543-4789-bf9d-dd668b912242

import Mathlib
import Definitions.hex_3f.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_MassConstUniqueOne
import Definitions.hex_f7.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_AbsNormSpanNatCast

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
theorem _root_.solution {T : ℕ} (hT : 0 < T) : Ideal.span {((T : ℕ) : 𝓞 F)} ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact_mod_cast hT.ne'
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
