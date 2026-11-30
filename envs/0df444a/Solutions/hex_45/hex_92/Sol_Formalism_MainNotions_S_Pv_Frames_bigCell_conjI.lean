-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Frames.bigCell_conjI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:40:37.249742+00:00
-- url     : https://prove2.me/submissions/8345a0c1-745f-49bb-a74d-c0b7154a4a1b

import Definitions.hex_24.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTor
import Definitions.hex_5f.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BigCellConjI
import Theorems.hex_20.hex_0c.Thm_Formalism_MainNotions_S_Pv_Frames_bigCell_dT
import Theorems.hex_4c.hex_94.Thm_Formalism_MainNotions_S_Pv_Frames_conjI_eq_self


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
theorem _root_.solution {k r : ℕ} (c : Fin r → ℂ) (μ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    tTi k r * bigCell k r c μ * tT k r = bigCell k r c μ := conjI_eq_self (bigCell_dT c μ)
end Formalism.MainNotions.S.Pv.Frames
