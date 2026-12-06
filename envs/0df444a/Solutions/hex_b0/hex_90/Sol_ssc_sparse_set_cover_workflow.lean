-- Prove2me | solution 1 for ssc_sparse_set_cover_workflow
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:38:43.333388+00:00
-- url     : https://prove2.me/submissions/7d06edd6-efc2-4184-8dd9-21c4fd6d4a6a

import Definitions.hex_76.hex_0e.Def_SscCoverScan
import Theorems.hex_b6.hex_30.Thm_ssc_local_predicate_workflow
import Theorems.hex_c5.hex_90.Thm_ssc_sparse_cover_cost_witness
import Theorems.hex_d1.hex_13.Thm_ssc_d1_residue_arithmetic

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction Ssc.TapeTask

theorem solution :
    ∃Q : TapeTask.Program,∃e c : ℕ,0<c ∧ ∀{n m z B a fee : ℕ} (sets : Fin m→Finset (Fin n)) (hz : 0<z),
      2≤B → (CoverNative.env sets z).length≤B → CoverGuess.width n z≤B → a≤B → 0<fee →
      (∀j<2^CoverGuess.width n z,2^⌈(c:ℝ)*cspExponent (CoverNative.chosenInput sets hz (CoverMinimum.cursor n z j)).s⌉₊≤fee) →
      let answer := CoverMinimum.seen sets hz a (2^CoverGuess.width n z)
      Executes Q e B (2^CoverGuess.width n z*fee) (threeWords (CoverNative.env sets z) [] (natWord a))
        (threeWords (CoverNative.env sets z) [] (natWord answer)) ∧
      answer≤a ∧ ∀r,answer≤r ↔ a≤r ∨ CoverMinimum.budget sets r := by
  let alu : BinaryMagnitude.Sound := fun p=>ssc_d1_residue_arithmetic p (fun _=>[])
  obtain ⟨P,d,c,pos,net⟩ := ssc_local_predicate_workflow CoverGate.gate (CoverGate.routine alu) 2 2 (by decide)
  obtain ⟨v,call⟩ := NetworkCall.run (CoverNative.inCode alu) (CoverNative.outCode alu) P d CoverGate.gate c 2 2 net
  let V := NetworkCall.program (CoverNative.inCode alu) (CoverNative.outCode alu) P
  obtain ⟨e,fold⟩ := CoverScan.run V v
  refine ⟨CoverScan.program V,e,c,pos,?_⟩
  intro n m z B a fee sets hz big space width bound positive per answer
  let env_ := CoverNative.env sets z
  let W := CoverGuess.width n z
  have visits (j : ℕ) (hj : j<2^W) :
      let w := CoverMinimum.cursor n z j
      let acc := CoverMinimum.seen sets hz a j
      Executes V v B fee (threeWords env_ w (natWord acc)) (threeWords env_ w (natWord (CoverNative.update sets hz w acc))) := by
    intro w acc
    let I := CoverNative.chosenInput sets hz w
    obtain ⟨ok,ell,_⟩ := CoverNative.proofInput sets hz w
    have bytes : w.length=W := ChunkChoice.width ..
    have bank : Resources.Fits (threeWords env_ w (natWord acc)) B := RecursiveDriver.fit3 space (bytes.le.trans width)
      (by rw [lengthNat]; exact (CoverMinimum.bounded sets hz a j).trans bound)
    have visited := call I (threeWords env_ w (natWord acc)) (rawWords env_ w (natWord acc)) B ok ell big bank (CoverNative.setup sets hz w acc)
    rw [CoverNative.done_ sets hz w acc] at visited
    exact weaken visited (by omega) le_rfl (per j hj)
  refine ⟨fold sets hz big space width bound positive visits,CoverMinimum.bounded sets hz a _,?_⟩
  intro r
  rw [CoverMinimum.minimum]
  exact or_congr_right (ssc_sparse_cover_cost_witness sets hz r).symm
