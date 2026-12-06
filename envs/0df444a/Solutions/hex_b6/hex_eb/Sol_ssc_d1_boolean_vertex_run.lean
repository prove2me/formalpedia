-- Prove2me | solution 1 for ssc_d1_boolean_vertex_run
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:03:34.882213+00:00
-- url     : https://prove2.me/submissions/a5086886-72b3-4cce-a4bc-0350c5e3d112

import Definitions.hex_8c.hex_e7.Def_SscVertexValue
import Definitions.hex_2b.hex_2b.Def_SscBooleanLift
import Definitions.hex_fb.hex_74.Def_SscStackIO

open Ssc Ssc.D1

private theorem bitRecord {l r e : ℕ} (s p : ℕ) (G : Network l r e)
    (v : Vertex (booleanLift s p G)) (args : List Bool) :
    VertexProof.outputWord p ((Sum.elim G.left G.right v).eval args) =
      record (booleanLift s p G) (booleanEntry s p G v args) := by
  cases p with
  | zero => simp [VertexProof.outputWord,record,booleanLift,show List.finRange 1=[0] by rfl]
  | succ p =>
    have cap : 1<2^(p+1) := Nat.one_lt_pow (by omega) (by decide)
    have one : ((1:Polynomial (ZMod (2^(p+1)))).coeff 0).val=1 := by
      rw [Polynomial.coeff_one_zero,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt cap]
    cases yes : (Sum.elim G.left G.right v).eval args <;>
      simp only [VertexProof.outputWord,record,booleanEntry,booleanLift,show List.finRange 1=[0] by rfl,
        List.flatMap_cons,List.flatMap_nil,List.append_nil,Fin.val_zero,yes,Bool.false_eq_true,if_false,if_true]
    · change false::List.replicate p false=(List.finRange (p+1)).map (fun b : Fin (p+1) =>
        ((0:Polynomial (ZMod (2^(p+1)))).coeff 0).val.testBit b.val)
      simp [List.finRange_succ,Function.comp_def]
    · change true::List.replicate p false=(List.finRange (p+1)).map (fun b : Fin (p+1) =>
        ((1:Polynomial (ZMod (2^(p+1)))).coeff 0).val.testBit b.val)
      simp only [one]
      simp [List.finRange_succ,List.map_map,Function.comp_def,Nat.testBit_succ,Nat.testBit_one_zero]

attribute [local irreducible] VertexProgram.evaluator

set_option maxHeartbeats 600000 in
set_option maxRecDepth 8192 in
theorem solution {l r e : ℕ} (s p : ℕ) (G : Network l r e)
    (v : Vertex (booleanLift s p G)) (args : List Bool) :
    VertexProgram.evaluator.result (StackCode.initialBanks 19 (query (booleanLift s p G) v args)) 0 =
      record (booleanLift s p G) (booleanEntry s p G v args) := by
  let I := booleanLift s p G
  let op := Sum.elim G.left G.right v
  let bank := StackCode.initialBanks 19 (query I v args)
  have h : (VertexProof.rowAt I v).description=op.encode.flatMap symbolBits := by cases v <;> rfl
  have raw : bank VertexProgram.input=VertexProof.stream (query I v args) [] := by
    simp [bank,StackCode.initialBanks,VertexProof.stream]
  have answer := VertexProof.evaluatorValue I v args op h bank raw
  dsimp only [bank,op,I] at answer
  calc
    _ = VertexProof.outputWord p ((Sum.elim G.left G.right v).eval args) := answer
    _ = _ := bitRecord s p G v args
