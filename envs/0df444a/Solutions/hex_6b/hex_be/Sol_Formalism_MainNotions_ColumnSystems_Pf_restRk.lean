-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.restRk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:31:16.922663+00:00
-- url     : https://prove2.me/submissions/e0095964-3a3b-415f-b295-811190a4c4f0

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
import Theorems.hex_29.hex_e7.Thm_Formalism_MainNotions_ColumnSystems_Pf_rkAt_all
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
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution : RestRk := by
  unfold RestRk
  exact TransportedAlt.mono (fun C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc _ => rkAt_all C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc) thr_std
end Formalism.MainNotions.ColumnSystems.Pf
