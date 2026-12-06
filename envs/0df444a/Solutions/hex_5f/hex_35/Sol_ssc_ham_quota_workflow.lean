-- Prove2me | solution 1 for ssc_ham_quota_workflow
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:44:54.012612+00:00
-- url     : https://prove2.me/submissions/7d4541a8-d406-423b-95d3-634351b63e8c

import Definitions.hex_32.hex_36.Def_SscTourNative
import Definitions.hex_f1.hex_02.Def_SscTourCall
import Theorems.hex_b6.hex_30.Thm_ssc_local_predicate_workflow
import Theorems.hex_d1.hex_13.Thm_ssc_d1_residue_arithmetic

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction Ssc.TapeTask
set_option maxHeartbeats 1200000
attribute [local irreducible] TourNative.chosen TourNative.success TourFields.picked TourFields.width

theorem solution :
    ∃P : Program,∃e c : ℕ,0<c ∧ ∀{B R : ℕ} (ctx : List Bool) (seed : Bool),
      2≤B → ctx.length≤B → 0<R →
      (∀j<2^TourNative.bits ctx,let w := AssignmentTask.cursor (TourNative.bits ctx) j
        2^⌈(c:ℝ)*cspExponent (TourNative.chosen (TourNative.changeGuess ctx w)).s⌉₊≤R) →
      Executes P e B (2^TourNative.bits ctx*R) (threeWords ctx [] [seed])
        (threeWords ctx [] [seed || TourNative.result ctx]) := by
  let alu : BinaryMagnitude.Sound := fun p=>ssc_d1_residue_arithmetic p (fun _=>[])
  obtain ⟨Q,d,c,pos,solver⟩ := ssc_local_predicate_workflow TourGate.gate (TourGate.routine alu) 2 2 (by decide)
  obtain ⟨a,call⟩ := NetworkCall.run (TourNative.inCode alu) (TourNative.outCode alu) Q d TourGate.gate c 2 2 solver
  let V := NetworkCall.program (TourNative.inCode alu) (TourNative.outCode alu) Q
  obtain ⟨e,scan⟩ := TourCall.scan TourNative.bits TourNative.bitsCode V a
  refine ⟨QuantifiedScan.program TourNative.bits TourNative.bitsCode V,e,c,pos,?_⟩
  intro B R ctx seed big fit positive per
  apply scan ctx seed (fun w=>TourNative.success (TourNative.changeGuess ctx w)) big fit positive
  intro H high width j small a w
  let k := TourNative.changeGuess ctx w
  let I := TourNative.chosen k
  have ok := TourNative.eligible k
  have len : w.length=TourNative.bits ctx := ChunkChoice.width ..
  have enough := RecursiveDriver.fit3 (fit.trans high) (len.le.trans width) (show [a].length≤H by simp;omega)
  have step := call I (threeWords ctx w [a]) (rawWords ctx w [a]) H ok.1 ok.2.1 (big.trans high) enough (TourNative.setup ..)
  rw [TourNative.done_] at step
  exact weaken step (by omega) le_rfl (per j small)
