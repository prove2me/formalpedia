-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalEquivGen.zMemXplusQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:29:33.247133+00:00
-- url     : https://prove2.me/submissions/ad81ccb1-8e6e-49e7-bb85-9096acb62a71

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f8.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGeneral_ScalarFactorEqOneOfLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScalEquivGen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
namespace PI.UnitaryGroupMassFormula.ScalEquivGen
theorem _root_.solution {r : ℕ} {T : E} (F : LFlag S r T) : F.fl.z ∈ Xplus F := by
  show F.fl.z ∈ F.fl.X ⊔ Submodule.span E {F.fl.z}
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
end PI.UnitaryGroupMassFormula.ScalEquivGen
