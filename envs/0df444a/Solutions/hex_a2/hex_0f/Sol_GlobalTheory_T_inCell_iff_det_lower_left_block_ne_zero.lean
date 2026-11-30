-- Prove2me | solution 1 for GlobalTheory.T.inCell_iff_det_lower_left_block_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T21:37:18.256655+00:00
-- url     : https://prove2.me/submissions/3750d1ff-98d3-46ce-80ea-d61a62d622a1

import Mathlib
import Definitions.hex_c0.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InCellIffDetNeZero
import Definitions.hex_34.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnipVal
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_d4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InCellIffDetNeZeroStatement
import Theorems.hex_92.hex_25.Thm_GlobalTheory_KSp_inCell_iff_det_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.KSp GlobalTheory.SplitUnitary
open GlobalTheory.WeilM (UG IsQuad IsHerm ResEtaPow)
open GlobalTheory.SplitWeil (SB nabs)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [CharZero F] (E : Type) [Field E] [Algebra F E] (c : E →ₐ[F] E) (δ : E) (hE : IsQuad c δ) (ν : Type) [Fintype ν] [DecidableEq ν] (g : UG c (stdJ ν E)), InCell c g ↔ ((mat c g).toBlocks₂₁).det ≠ 0 := by
  first | exact @GlobalTheory.KSp.inCell_iff_det_ne_zero | exact GlobalTheory.KSp.inCell_iff_det_ne_zero | (intros; apply GlobalTheory.KSp.inCell_iff_det_ne_zero <;> assumption)
end _root_.GlobalTheory.T
