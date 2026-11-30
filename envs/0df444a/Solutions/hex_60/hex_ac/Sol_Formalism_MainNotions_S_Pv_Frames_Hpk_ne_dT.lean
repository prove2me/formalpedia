-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Frames.Hpk_ne_dT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:35:49.217409+00:00
-- url     : https://prove2.me/submissions/1ca00192-533a-4c47-b155-c3996f682ff3

import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_24.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTor
import Theorems.hex_8f.hex_79.Thm_Formalism_MainNotions_S_Pv_Frames_dT_pair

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
theorem _root_.solution {k r : ℕ} (i j : Fin (2 * r + k + 1)) (h : Hpk k r i j ≠ 0) : dT k r i = dT k r j := by
  unfold Hpk at h
  split_ifs at h with h1 h2 h3 h4
  · exact (dT_pair i j h1.1 h1.2).symm
  · exact dT_pair j i h2.1 (by have := h2.2; omega)
  · rw [h3.2.2]
  · rw [h3.2.2]
  · exact absurd rfl h
end Formalism.MainNotions.S.Pv.Frames
