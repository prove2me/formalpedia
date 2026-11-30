-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.Reassemble.lamL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:10:27.161642+00:00
-- url     : https://prove2.me/submissions/54d62efa-1d66-4d89-a0dd-c3116320a267

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_82.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLambdaPullRhoIdentity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec GlobalTheory.TorsionForm.OneVec.Reassemble
namespace GlobalTheory.TorsionForm.OneVec.Reassemble
theorem _root_.solution {g : ℕ} (S : Finset (Fin (1 + 1))) (x : Ext (1 + 1 + g)) (U : Finset (Fin (1 + 1 + g))) :
    lamL S x U = (if Fin.castAdd 1 (0 : Fin 1) ∈ S then wedge (Fin.castAdd g (Fin.castAdd 1 (0 : Fin 1))) else id)
      ((if Fin.natAdd 1 (0 : Fin 1) ∈ S then wedge (Fin.castAdd g (Fin.natAdd 1 (0 : Fin 1))) else id) x) U := by
  unfold lamL; split_ifs <;> rfl
end GlobalTheory.TorsionForm.OneVec.Reassemble
