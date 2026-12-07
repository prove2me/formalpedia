-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.ChiExCM.mem_normOne
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:01:40.59548+00:00
-- url     : https://prove2.me/submissions/d968a6e7-b408-49df-bf23-7af148fbdca4

import Mathlib
import Definitions.hex_47.hex_84.Def_Formalism_PeriodIntegrals_ChiExCM
import Definitions.hex_07.hex_19.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CharExtend
import Definitions.hex_9d.hex_6b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormOneCharacters_NormOneCharacterApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ChiExCM
open NumberField
variable {E : Type} [Field E] [NumberField E]
theorem solution (c : E →+* E) (u : Eˣ) : u ∈ normOne c ↔ (u : E) * c u = 1 := by 
  exact Iff.rfl
