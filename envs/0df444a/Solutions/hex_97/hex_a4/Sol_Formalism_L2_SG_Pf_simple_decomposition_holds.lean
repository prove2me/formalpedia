-- Prove2me | solution 1 for Formalism.L2.SG.Pf.simple_decomposition_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:43:38.363404+00:00
-- url     : https://prove2.me/submissions/f62eb780-f53a-45d5-b85a-10e7b831a0cf

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_3b.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellBru
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Theorems.hex_b5.hex_88.Thm_Formalism_L2_SG_Pf_sgLo_mul
import Theorems.hex_0a.hex_f5.Thm_Formalism_L2_SG_Pf_sgUp_mul
import Theorems.hex_7c.hex_9a.Thm_Formalism_L2_SG_Pf_cell_move
import Theorems.hex_31.hex_db.Thm_Formalism_L2_SG_Pf_simple_eq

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf
theorem _root_.solution : DecompSimple := by
  intro K _ _ N p L U L' U' hL hU hL' hU' e
  obtain ⟨hn, hm, hnm, eL, eU⟩ := cell_move hL hU hL' hU' e
  have hs := simple_eq p hn hm hnm
  rw [← eL, ← eU, sgLo_mul hL' hn, sgUp_mul hm hU, hs]; ring
end Formalism.L2.SG.Pf
