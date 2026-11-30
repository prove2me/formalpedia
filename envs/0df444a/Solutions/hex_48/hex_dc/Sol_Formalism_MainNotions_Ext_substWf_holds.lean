-- Prove2me | solution 1 for Formalism.MainNotions.Ext.substWf_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:52:18.466554+00:00
-- url     : https://prove2.me/submissions/b5a2a6b3-638f-46b8-b059-40623e18a4b6

import Definitions.hex_17.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_EndIntWOf
import Definitions.hex_70.hex_be.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WfSubst
import Definitions.hex_9a.hex_0c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WfRing
import Mathlib
import Definitions.hex_ea.hex_94.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_EvenPowerSeries_WqEven
import Definitions.hex_85.hex_55.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittLogarithm
import Definitions.hex_62.hex_bd.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittFrobeniusEnd
import Definitions.hex_88.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWOfOkp
import Theorems.hex_ad.hex_39.Thm_witt_substitution


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
namespace Formalism.MainNotions.Ext
theorem _root_.solution : SubstWf :=
  fun p _ σ f a hf ha h0 => witt_substitution p σ f a hf (fun n => ⟨0, by rw [pow_zero, one_mul]; exact ha n⟩) h0
end Formalism.MainNotions.Ext
