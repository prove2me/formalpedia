-- Prove2me | solution 1 for GlobalTheory.CompactHarm.polar_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:40:57.923056+00:00
-- url     : https://prove2.me/submissions/36b38628-b6cc-4897-827a-756d498c9121

import Mathlib
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm GlobalTheory.Harm.HighestUnique
open GlobalTheory GlobalTheory.CompactHarm
variable {σ τ : Type} {k l m p q : ℕ}
namespace GlobalTheory.CompactHarm
theorem _root_.solution (f : τ → σ) (hf : Function.Injective f) (u v : τ) (Q : MvPolynomial τ ℂ) :
    X (f u) * pderiv (f v) (rename f Q) = rename f (X u * pderiv v Q) := by
  rw [pderiv_rename hf, map_mul, rename_X]
end GlobalTheory.CompactHarm
