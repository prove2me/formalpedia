-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.explicit_formula_bound_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:48:30.584542+00:00
-- url     : https://prove2.me/submissions/af123c55-a095-40eb-8a38-2a90fd0c2019

import Definitions.hex_b4.hex_b3.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_ExplicitFormula
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_0e.hex_eb.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FamilyExplicitFormulaHolds
import Theorems.hex_07.hex_de.Thm_explicitFormula_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.ShortIntervalPrimes
namespace Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution : ∃ C : ℝ, 0 < C ∧ ∀ D : Formalism.BasicNotions.D7, adm7 D C :=
  let ⟨C, hC, hh⟩ := explicitFormula_closed
  ⟨C, hC, fun _ => hh⟩
end Formalism.MainNotions.ShortIntervalPrimes
