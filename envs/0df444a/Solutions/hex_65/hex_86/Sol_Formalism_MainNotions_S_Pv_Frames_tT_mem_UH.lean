-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Frames.tT_mem_UH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:13:42.165143+00:00
-- url     : https://prove2.me/submissions/c89017f2-f2b7-4c06-bd1c-15c76b74b55c

import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_24.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTor
import Theorems.hex_4c.hex_94.Thm_Formalism_MainNotions_S_Pv_Frames_conjI_eq_self
import Theorems.hex_60.hex_ac.Thm_Formalism_MainNotions_S_Pv_Frames_Hpk_ne_dT
import Theorems.hex_35.hex_03.Thm_Formalism_MainNotions_S_Pv_Frames_conjT_tT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Frames
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S
namespace Formalism.MainNotions.S.Pv.Frames
theorem _root_.solution (k r : ℕ) : tT k r ∈ UH (Hpk k r) := by
  show (tT k r)ᴴ * Hpk k r * tT k r = Hpk k r
  rw [conjT_tT]
  exact conjI_eq_self (fun i j h => Hpk_ne_dT i j h)
end Formalism.MainNotions.S.Pv.Frames
