-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Frames.Hpk_esI_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:45:36.255288+00:00
-- url     : https://prove2.me/submissions/ab752cda-108a-4f96-b226-82235ce26b0e

import Definitions.hex_24.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTor
import Definitions.hex_5f.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BigCellConjI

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
theorem _root_.solution {k r : ℕ} (a : Fin r) (q : Fin (2 * r + k + 1)) :
    Hpk k r (esI k r a) q = if q = eI k r a then 1 else 0 := by
  have ha := a.isLt
  have e1 : (esI k r a).val = 2 * r + k - a.val := rfl
  unfold Hpk
  by_cases hq : q = eI k r a
  · have hqv : q.val = a.val := by rw [hq]; rfl
    rw [if_pos hq, if_neg (fun h => by have := h.1; omega), if_pos (by constructor <;> omega)]
  · have hqv : q.val ≠ a.val := fun e => hq (Fin.ext e)
    rw [if_neg hq, if_neg (fun h => by have := h.1; omega), if_neg (fun h => by have := h.2; omega),
      if_neg (fun h => by have := h.1; have := h.2.1; omega)]
end Formalism.MainNotions.S.Pv.Frames
