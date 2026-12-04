-- Prove2me | solution 1 for GlobalTheory.ExpCartan.im_star_dotProduct_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:13:39.05957+00:00
-- url     : https://prove2.me/submissions/ddcfb00b-67d6-41d9-9f1e-fde42f224183

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_41.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLieAlgebraExpEqOfCommuteCartanInvolution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.ExpCartan
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace GlobalTheory.ExpCartan
theorem _root_.solution {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : Mᴴ = M)
    (x : Fin n → ℂ) : (star x ⬝ᵥ M *ᵥ x).im = 0 := by
  have h : star (star x ⬝ᵥ M *ᵥ x) = star x ⬝ᵥ M *ᵥ x := by
    rw [← Matrix.star_dotProduct, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hM]
  exact Complex.conj_eq_iff_im.1 h
end GlobalTheory.ExpCartan
