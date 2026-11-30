-- Prove2me | solution 1 for GlobalTheory.OffDiagK.row_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T18:12:51.971984+00:00
-- url     : https://prove2.me/submissions/a0511573-55ed-4475-abab-fc3a42c9a3e3

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_74.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompact
import Theorems.hex_a8.hex_57.Thm_GlobalTheory_OffDiagK_Jm_eq
import Theorems.hex_3f.hex_bc.Thm_P2M_GlobalTheory_OffDiagK_mul_star_self__b749651f0c78

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open Formalism.REAL (UJ KG toM toMK muK expG inG Jm Kset)
open GlobalTheory GlobalTheory.OffDiagK
namespace GlobalTheory.OffDiagK
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) (M : Matrix (Fin n) (Fin n) ℂ)
    (h : M * Jm ε * Mᴴ = Jm ε) (a : Fin n) :
    ∑ b, sgn ε b * ‖M a b‖ ^ 2 = sgn ε a := by
  have ha := congrFun (congrFun h a) a
  rw [Jm_eq, Matrix.mul_apply] at ha
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq] at ha
  apply Complex.ofReal_injective
  push_cast
  rw [← ha]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_right_comm, mul_star_self']; push_cast; ring
end GlobalTheory.OffDiagK
