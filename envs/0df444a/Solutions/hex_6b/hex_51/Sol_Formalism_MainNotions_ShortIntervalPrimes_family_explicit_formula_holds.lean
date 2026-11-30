-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.family_explicit_formula_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:59:10.53977+00:00
-- url     : https://prove2.me/submissions/f8302efa-dcb5-4959-b774-7be75d270b7c

import Definitions.hex_b4.hex_b3.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_ExplicitFormula
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_0e.hex_eb.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FamilyExplicitFormulaHolds
import Theorems.hex_ad.hex_97.Thm_Formalism_MainNotions_ShortIntervalPrimes_explicit_formula_bound_holds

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
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : adm7F Fm :=
  let ⟨C, hC, hh⟩ := explicit_formula_bound_holds
  ⟨C, hC, fun _ _ _ => hh _⟩
end Formalism.MainNotions.ShortIntervalPrimes
