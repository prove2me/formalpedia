-- Prove2me | solution 1 for GlobalTheory.T.kernelBasis_determinant_abs_at_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:35:25.273989+00:00
-- url     : https://prove2.me/submissions/97cea64e-65d5-411a-b7d9-c33b611e79eb

import Mathlib
import Definitions.hex_8a.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelBasisDeterminantAbsAtPlace
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_a0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelBasisDeterminantAbsAtPlaceStatement
import Theorems.hex_f2.hex_45.Thm_GlobalTheory_SatakeUnitDeterminantBasis_detB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (Dx : DivX D) (Tw : TwForms D) (E : KerEnt D Dx Tw) (u : D.what₂.Word) (μ : D.what₂.Tup) (O : GL3Theta.LiftObj D (D.chTw u μ)) (w : D.what₂.places.Pl) (T : GL3Columns.KFTie E O w), T.detB := by
  first | exact @GlobalTheory.SatakeUnitDeterminantBasis.detB | exact GlobalTheory.SatakeUnitDeterminantBasis.detB | (intros; apply GlobalTheory.SatakeUnitDeterminantBasis.detB <;> assumption)
end _root_.GlobalTheory.T
