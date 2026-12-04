-- Prove2me | solution 1 for GlobalTheory.KFixIrr.DegSucc.dg_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:18:53.32317+00:00
-- url     : https://prove2.me/submissions/712c12bb-9ea2-4eb9-9d58-e1d40af44253

import Mathlib
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
import Definitions.hex_c0.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeSuccSpanMultiplication

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.RealLift MvPolynomial
open GlobalTheory GlobalTheory.KFixIrr GlobalTheory.KFixIrr.DegSucc
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ℕ}
namespace GlobalTheory.KFixIrr.DegSucc
theorem _root_.solution {σ : Type} (s t : σ →₀ ℕ) :
    ((s + t).sum fun _ e => e) = (s.sum fun _ e => e) + (t.sum fun _ e => e) :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
end GlobalTheory.KFixIrr.DegSucc
