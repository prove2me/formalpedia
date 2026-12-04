-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.JacV_diag_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:45:41.491127+00:00
-- url     : https://prove2.me/submissions/b87d7a54-f09b-42af-8c74-20f1a6c4faca

import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_dc.hex_3f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObjInhab
import Theorems.hex_bd.hex_17.Thm_Formalism_L2_SG_RealObj_Dl_diagonal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj
namespace Formalism.L2.SG.RealObj
theorem _root_.solution (c : Fin 2 → ℂ) : JacV (Matrix.diagonal c) = (‖c 0‖ ^ 2) ^ 2 := by
  have h1 : Dl (Matrix.diagonal c) 1 = c 0 := by
    rw [Dl_diagonal _ 1 (by norm_num), Fin.prod_univ_one]
    rfl
  unfold JacV
  rw [Finset.Icc_self, Finset.prod_singleton, h1]
  rfl
end Formalism.L2.SG.RealObj
