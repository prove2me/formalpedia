-- Prove2me | solution 1 for GlobalTheory.FormalCalc.subst_elim_elim_X
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T12:57:16.335858+00:00
-- url     : https://prove2.me/submissions/ea9be8b4-e9a6-4dbe-a1db-e4792ee557cf

import Mathlib
import Definitions.hex_1a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NatCastMulCoeffOfPderivEq
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalExpMulFormalExpNeg
import Definitions.hex_9f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalLogEqSumOfMultiplicativeParam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FormalCalc
open MvPowerSeries Sum
variable {σ τ ι κ μ A : Type*} [CommRing A]
namespace GlobalTheory.FormalCalc
theorem _root_.solution (f : MvPowerSeries (σ ⊕ τ ⊕ ι) A) :
    subst (Sum.elim (fun i => X (inl i)) (Sum.elim (fun j => X (inr (inl j)))
      fun j => X (inr (inr j))) : σ ⊕ τ ⊕ ι → MvPowerSeries (σ ⊕ τ ⊕ ι) A) f = f := by
  have : (Sum.elim (fun i => X (inl i)) (Sum.elim (fun j => X (inr (inl j)))
      fun j => X (inr (inr j))) : σ ⊕ τ ⊕ ι → MvPowerSeries (σ ⊕ τ ⊕ ι) A) = X := by
    funext i; rcases i with i | i | i <;> rfl
  rw [this, subst_self, id]
end GlobalTheory.FormalCalc
