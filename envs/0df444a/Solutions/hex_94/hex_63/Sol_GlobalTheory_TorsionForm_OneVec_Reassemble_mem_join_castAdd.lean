-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.Reassemble.mem_join_castAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:11:56.922484+00:00
-- url     : https://prove2.me/submissions/366735b2-aedf-4ad8-ae27-1afebe964812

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
theorem _root_.solution {m g : ℕ} (S : Finset (Fin m)) (Z : Finset (Fin g)) (i : Fin m) :
    Fin.castAdd g i ∈ join S Z ↔ i ∈ S := by
  simp [join, Fin.castAdd_inj]
  intro x hx h
  exact absurd h (by simp [Fin.ext_iff]; omega)
end GlobalTheory.TorsionForm.OneVec.Reassemble
