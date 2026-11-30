-- Prove2me | solution 1 for PI.DvRows.dvProjRows_of_pieces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:30:18.730707+00:00
-- url     : https://prove2.me/submissions/3f6aa3da-cb85-4f4d-9d5c-eb4eb8b5c89b

import Mathlib
import Definitions.hex_08.hex_0a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionRows_AsmBound
import Definitions.hex_57.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionRows_AsmDual
import Theorems.hex_5b.hex_19.Thm_PI_DvRows_partB_of_pieces
import Theorems.hex_e9.hex_32.Thm_PI_DvRows_dvProjRows_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.DvRows
open NumberField IsDedekindDomain Formalism.BasicNotions PI.Dv Formalism.LFunctionChainParameters.LLcv
namespace PI.DvRows
theorem _root_.solution (hFG : LamFG) (hAd : Adapted) (hCS : GramCS) (hAI : ArchIdentity)
    (hLG : LocalGamma) (hLP : LocalPairing) (hCP : ConjPrime) (hNF : NormFinsum) : PI.Dv.division_rows_base_level :=
  dvProjRows_of (partB_of_pieces hFG hAd hCS hAI hLG hLP hCP hNF)
end PI.DvRows
