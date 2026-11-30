-- Prove2me | solution 1 for GlobalTheory.DetDeriv.det_updateRow_eq_sum_adjugate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:56:03.765692+00:00
-- url     : https://prove2.me/submissions/db819be5-ceb4-4907-b802-14d33d6c6590

import Mathlib
import Definitions.hex_f7.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationDetEqDoubleSumAdjugateEntry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open GlobalTheory GlobalTheory.DetDeriv
namespace GlobalTheory.DetDeriv
theorem _root_.solution {R : Type} [CommRing R] {ι : Type} [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι R) (t : ι) (v : ι → R) :
    (M.updateRow t v).det = ∑ j, M.adjugate j t * v j := by
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec]
  simp [dotProduct, transpose_apply]
end GlobalTheory.DetDeriv
