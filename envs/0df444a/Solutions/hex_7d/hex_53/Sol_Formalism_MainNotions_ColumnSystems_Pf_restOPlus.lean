-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.restOPlus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:53:08.596134+00:00
-- url     : https://prove2.me/submissions/5f3fbbbd-8844-47ef-ba64-32f6df5f9ffe

import Definitions.hex_b3.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SymbolFormOfOrthogonality
import Definitions.hex_15.hex_3e.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_OPlusAtOf
import Theorems.hex_87.hex_0d.Thm_Formalism_MainNotions_ColumnSystems_Pf_oPlusAt_of
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3c.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Closed_mono
import Theorems.hex_71.hex_69.Thm_Formalism_MainNotions_ColumnSystems_InWin_mono
import Theorems.hex_72.hex_26.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_mono
import Theorems.hex_f9.hex_fa.Thm_Formalism_MainNotions_ColumnSystems_Pf_thr_std


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution : RestOPlus := by
  exact TransportedAlt.mono (fun C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc h => oPlusAt_of h.2) thr_std
end Formalism.MainNotions.ColumnSystems.Pf
