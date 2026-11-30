-- Prove2me | solution 1 for GlobalTheory.posDef_one_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:12:44.357976+00:00
-- url     : https://prove2.me/submissions/29d39313-c783-41cb-bb37-4c432ec1cd07

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Theorems.hex_a5.hex_dd.Thm_GlobalTheory_re_dotProduct_diagonal_add_pos_of_support

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open GlobalTheory
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
namespace GlobalTheory
theorem _root_.solution {E : Matrix n n ℂ} (hE : E.IsHermitian) (hE1 : ‖E‖ < 1) :
    (1 + E).PosDef := by
  have hH : (1 + E).IsHermitian := isHermitian_one.add hE
  refine PosDef.of_dotProduct_mulVec_pos hH fun x hx => ?_
  have h := re_dotProduct_diagonal_add_pos_of_support (j := fun _ => 1) hE1
    (star_ne_zero.2 hx) fun _ _ => rfl
  rw [star_star, diagonal_one] at h
  rw [Complex.pos_iff]
  exact ⟨h, (hH.im_star_dotProduct_mulVec_self x).symm⟩
end GlobalTheory
