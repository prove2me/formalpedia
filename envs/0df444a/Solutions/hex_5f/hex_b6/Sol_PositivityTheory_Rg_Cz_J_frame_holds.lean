-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.J.frame_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:47:15.57873+00:00
-- url     : https://prove2.me/submissions/4c57b149-8e14-4f07-98c4-0304abdcffb3

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_5d.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_FrameExistence_FrameHolds
import Theorems.hex_70.hex_2c.Thm_PositivityTheory_Rg_Cz_J_span_fr
import Theorems.hex_da.hex_3c.Thm_PositivityTheory_Rg_Cz_J_cst_anti
import Theorems.hex_e6.hex_34.Thm_PositivityTheory_Rg_Cz_J_cst_comm
import Theorems.hex_9e.hex_db.Thm_PositivityTheory_Rg_Cz_J_cst_third

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.J
open PositivityTheory.Rg.Cz
namespace PositivityTheory.Rg.Cz.J
theorem _root_.solution : Frame := by
  intro E _ _ a
  exact ⟨span_fr, cst, cst_anti, cst_comm, cst_third⟩
end PositivityTheory.Rg.Cz.J
