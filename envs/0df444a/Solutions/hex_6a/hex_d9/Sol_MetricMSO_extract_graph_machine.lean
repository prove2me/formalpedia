-- Prove2me | solution 1 for MetricMSO.extract_graph_machine
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T06:34:52.14372+00:00
-- url     : https://prove2.me/submissions/e1bfe12c-d01e-4079-86f5-5394e75b8643

import Mathlib
import Definitions.hex_37.hex_db.Def_MetricMSO_encodeInput
import Theorems.hex_ce.hex_de.Thm_BinaryTM2_self_delimiting_arithmetic_codecs
import Theorems.hex_02.hex_6a.Thm_BinaryTM2_run_bitstack_procedure
import Definitions.hex_4d.hex_02.Def_OAILP_QF_BitStackDivision

namespace MetricMSO

open ExponomialAssortment.FPTAS (encodeNat)
open HMBinPacking (OutputsWithin)
open OAI.ExactQuantumFactoring.BitStackProgram

private abbrev Word := List Bool
private abbrev St := ℕ × Word
private def stateCode : St → Word := prodCode Nat.bits (id : Word → Word)
private def plain (x : St) := encodeNat x.1 ++ x.2

private def takeStep (b : Bool) (s : St) : St :=
  if s.1 = 0 then s else (s.1-1,b::s.2)

private noncomputable def takeStepP (b : Bool) : Procedure stateCode stateCode (takeStep b) := by
  let fst := Procedure.first Nat.bits (id : Word → Word)
  let snd := Procedure.second Nat.bits (id : Word → Word)
  let pred := Procedure.binarySub.comp (fst.pair (Procedure.constant stateCode Nat.bits 1))
  let add := Procedure.cons.comp ((Procedure.constant stateCode Procedure.boolCode b).pair snd)
  let action := pred.pair add
  let both := (Procedure.binaryZero.comp fst).pair (Procedure.identity stateCode)
  exact ((action.choose (Procedure.identity stateCode)).comp both).congrFun (fun s => by
    simp [Function.comp_def, takeStep])

private theorem step_growth (b : Bool) (s : St) :
    (stateCode (takeStep b s)).length ≤ (stateCode s).length+1 := by
  rcases s with ⟨k,x⟩
  by_cases h : k=0
  · simp [takeStep,h]
  · have hn := Nat.size_le_size (Nat.sub_le k 1)
    simp only [takeStep,h,if_false,stateCode,prodCode,pairBits_length,id_eq,List.length_cons,
      Nat.size_eq_bits_len]
    omega

private theorem takeFold (xs : Word) (k : ℕ) (acc : Word) :
    xs.foldl (bitAction (takeStep false) (takeStep true)) (k,acc) =
      (k-xs.length,(xs.take k).reverse ++ acc) := by
  induction xs generalizing k acc with
  | nil => simp
  | cons b xs ih =>
    cases k with
    | zero => cases b <;> simpa [bitAction,takeStep] using ih 0 acc
    | succ k =>
      cases b <;> simp [bitAction,takeStep,ih,List.reverse_cons,List.append_assoc]

private noncomputable def takeP : Procedure stateCode (id : Word → Word) (fun p => p.2.take p.1) := by
  let fst := Procedure.first Nat.bits (id : Word → Word)
  let snd := Procedure.second Nat.bits (id : Word → Word)
  let init := snd.pair (fst.pair (Procedure.constant stateCode (id : Word → Word) []))
  let fold := Procedure.foldBitsLinear (takeStepP false) (takeStepP true) 1
    (step_growth false) (step_growth true)
  exact (Procedure.reverse.comp (snd.comp (fold.comp init))).congrFun (fun x => by
    simp [Function.comp_def,takeFold])

private theorem graphPrefix :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ), ∀ (tag n : ℕ) (xs : Word),
      OutputsWithin M (encodeNat tag ++ (encodeNat n ++ xs)) (encodeNat n ++ xs.take (n*n))
        (p.eval (encodeNat tag ++ (encodeNat n ++ xs)).length + 1) := by
  obtain ⟨⟨⟨read⟩,⟨write⟩⟩,_⟩ := BinaryTM2.self_delimiting_arithmetic_codecs
  let fst := Procedure.first Nat.bits (id : Word → Word)
  let snd := Procedure.second Nat.bits (id : Word → Word)
  let square := Procedure.binaryMul.comp (fst.pair fst)
  let cut := takeP.comp (square.pair snd)
  let matrix := write.comp ((fst.pair cut).comp read)
  let strip := (snd.comp read).precompose (fun x : ℕ × St => (x.1, plain x.2))
  let decoded : Procedure (fun x : ℕ × St => encodeNat x.1 ++ plain x.2) plain Prod.snd :=
    strip.result (fun _ => rfl)
  let proc := matrix.comp decoded
  obtain ⟨M,hM⟩ := BinaryTM2.run_bitstack_procedure proc
  exact ⟨M,proc.bound,fun tag n xs => hM (tag,n,xs)⟩

/-- One machine extracts the exact published adjacency matrix prefix from all six task inputs.
Its polynomial charges for decoding binary dimensions, scanning the suffix and emitting the graph. -/
theorem certified_extract_graph_machine :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ), ∀ (task : Task) (I : Instance)
      (φ : Formula) (rV rE : ℕ) (w : Weights I rV rE),
      OutputsWithin M (encodeInput task I φ rV rE w) (encodeGraph I.G)
        (p.eval (encodeInput task I φ rV rE w).length + 1) := by
  classical
  obtain ⟨M,p,hp⟩ := graphPrefix
  refine ⟨M,p,?_⟩
  intro task I φ rV rE w
  let bits := (List.ofFn fun a : Fin I.n => List.ofFn fun b : Fin I.n => decide (I.G.Adj a b)).flatten
  have len : bits.length = I.n*I.n := by
    simp only [bits,List.length_flatten,← List.ofFn_comp',List.length_ofFn]
    simp
  have hi : ∃ tail, encodeInput task I φ rV rE w =
      encodeNat task.index ++ (encodeNat I.n ++ (bits ++ tail)) := by
    simp [encodeInput,encodeInstance,encodeGraph,bits,List.append_assoc]
  obtain ⟨tail,he⟩ := hi
  have hg : encodeGraph I.G = encodeNat I.n ++ bits := rfl
  rw [he,hg]
  have h := hp task.index I.n (bits ++ tail)
  rwa [← len,List.take_left] at h

end MetricMSO

open MetricMSO
open HMBinPacking (OutputsWithin)

theorem solution :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ), ∀ (task : Task) (I : Instance)
      (φ : Formula) (rV rE : ℕ) (w : Weights I rV rE),
      OutputsWithin M (encodeInput task I φ rV rE w) (encodeGraph I.G)
        (p.eval (encodeInput task I φ rV rE w).length + 1) := by
  apply MetricMSO.certified_extract_graph_machine <;> assumption
