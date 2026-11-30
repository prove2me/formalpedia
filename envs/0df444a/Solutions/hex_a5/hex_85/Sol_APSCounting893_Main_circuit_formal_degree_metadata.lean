-- Prove2me | solution 1 for APSCounting893.Main.circuit_formal_degree_metadata
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T04:00:42.461786+00:00
-- url     : https://prove2.me/submissions/a7ace7fc-d5e4-4206-9709-72f734563032

import Definitions.hex_12.hex_08.Def_APSCounting893_Main_ModularJacobianComputation
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main

lemma natList_getD_bound (xs : List ℕ) (M : ℕ) (h : ∀ d ∈ xs,d ≤ M) (i : ℕ) : (xs[i]?).getD 0 ≤ M := by
  cases hi : xs[i]? with
  | none => simp [hi]
  | some v => simpa only [hi,Option.getD_some] using h v (List.mem_of_getElem? hi)

lemma gateFormalDegree_le_double {n : ℕ} (xs : List ℕ) (M : ℕ) (hM : 1 ≤ M)
    (h : ∀ d ∈ xs,d ≤ M) (g : ArithmeticGate n) : gateFormalDegree xs g ≤ 2*M := by
  cases g with
  | «variable» i => change 1 ≤ 2*M;omega
  | «constant» cs => exact Nat.zero_le _
  | add a b | sub a b | div a b =>
    exact (max_le (natList_getD_bound xs M h a) (natList_getD_bound xs M h b)).trans (by omega)
  | mul a b =>
    have ha:=natList_getD_bound xs M h a
    have hb:=natList_getD_bound xs M h b
    change (xs[a]?).getD 0+(xs[b]?).getD 0 ≤ 2*M
    omega

lemma formalDegree_fold_bound {n : ℕ} (gs : List (ArithmeticGate n)) (xs : List ℕ) (M : ℕ)
    (hM : 1 ≤ M) (h : ∀ d ∈ xs,d ≤ M) :
    ∀ d ∈ gs.foldl (fun xs g => xs++[gateFormalDegree xs g]) xs,d ≤ 2^gs.length*M := by
  induction gs generalizing xs M with
  | nil => simpa using h
  | cons g gs ih =>
    have hnew : ∀ d ∈ xs++[gateFormalDegree xs g],d ≤ 2*M := by
      intro d hd
      rcases List.mem_append.mp hd with hd|hd
      · exact (h d hd).trans (by omega)
      · have heq : d=gateFormalDegree xs g := by simpa using hd
        rw [heq]
        exact gateFormalDegree_le_double xs M hM h g
    intro d hd
    have hh:=ih (xs++[gateFormalDegree xs g]) (2*M) (by omega) hnew d hd
    simpa [pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh

lemma formalDegrees_entry_le_exponential {n : ℕ} (C : ArithmeticCircuit n) (i : ℕ) :
    ((formalDegrees C)[i]?).getD 0 ≤ 2^C.gates.length := by
  apply natList_getD_bound
  simpa only [formalDegrees,mul_one] using formalDegree_fold_bound C.gates [] 1 le_rfl (by simp)

lemma outputFormalDegree_le_exponential {n : ℕ} (C : ArithmeticCircuit n) (j : Fin C.outputs.length) :
    outputFormalDegree C j ≤ 2^C.gates.length := formalDegrees_entry_le_exponential C C.outputs[j]

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def rawFormalGate (prior : List ℕ) (g : RawGate) : ℕ :=
  if g.1 = 0 then 1 else if g.1 = 1 then 0 else
  if g.1 = 4 then (prior[g.2.1]?).getD 0 + (prior[g.2.2.1]?).getD 0
  else max ((prior[g.2.1]?).getD 0) ((prior[g.2.2.1]?).getD 0)

def cappedFormalStep (input : List RawGate) (prior : List ℕ) (g : RawGate) : List ℕ :=
  prior ++ [min (2^input.length) (rawFormalGate prior g)]

def rawFormalDegrees (input : List RawGate) : List ℕ :=
  input.foldl (cappedFormalStep input) []

lemma native_rawFormalGate : ComputableTidilyInPolyTime
    (fun q : List ℕ × RawGate => rawFormalGate q.1 q.2)
    (encPair (encList encNat) encRawGate) encNat := by
  have hq := id' (encIn:=encPair (encList encNat) encRawGate)
  have ha := listGetD_binary (encA:=encNat) 0 hq.fst' hq.snd'.snd'.fst'
  have hb := listGetD_binary (encA:=encNat) 0 hq.fst' hq.snd'.snd'.snd'.fst'
  have hmax := ite_decide (binary_le' ha hb) hb ha
  have hmax' : ComputableTidilyInPolyTime
      (fun q : List ℕ × RawGate => max ((q.1[q.2.2.1]?).getD 0)
        ((q.1[q.2.2.2.1]?).getD 0)) (encPair (encList encNat) encRawGate) encNat := by
    apply hmax.of_enc_eq
    intro q
    simp only [List.getD_eq_getElem?_getD,Function.comp_apply]
    by_cases hh : (q.1[q.2.2.1]?).getD 0 ≤ (q.1[q.2.2.2.1]?).getD 0
    · simp only [if_pos hh,max_eq_right hh]
    · simp only [if_neg hh,max_eq_left (by omega : (q.1[q.2.2.2.1]?).getD 0 ≤ (q.1[q.2.2.1]?).getD 0)]
  exact (decide_eq' hq.snd'.fst' (const 0)).ite_decide (const 1)
    ((decide_eq' hq.snd'.fst' (const 1)).ite_decide (const 0)
      ((decide_eq' hq.snd'.fst' (const 4)).ite_decide (binary_add' ha hb) hmax'))

lemma native_cappedFormalStep : ComputableTidilyInPolyTime
    (fun q : (List RawGate × List ℕ) × RawGate => cappedFormalStep q.1.1 q.1.2 q.2)
    (encPair (encPair (encList encRawGate) (encList encNat)) encRawGate)
    (encList encNat) := by
  let encI := encPair (encPair (encList encRawGate) (encList encNat)) encRawGate
  have hq := id' (encIn:=encI)
  have hcap := binary_two_pow.comp ((length_list encRawGate).comp hq.fst'.fst')
  have hg := native_rawFormalGate.comp (hq.fst'.snd'.prod hq.snd')
  have hmin := ite_decide (binary_le' hcap hg) hcap hg
  have hmin' : ComputableTidilyInPolyTime
      (fun q : (List RawGate × List ℕ) × RawGate =>
        min (2^q.1.1.length) (rawFormalGate q.1.2 q.2)) encI encNat := by
    apply hmin.of_enc_eq
    intro q
    simp only [Function.comp_apply]
    by_cases hh : 2^q.1.1.length ≤ rawFormalGate q.1.2 q.2
    · simp only [if_pos hh,min_eq_left hh]
    · simp only [if_neg hh,min_eq_right (by omega : rawFormalGate q.1.2 q.2 ≤ 2^q.1.1.length)]
  exact listAppend' hq.fst'.snd' (cons' hmin' (const []))

lemma cappedFormalStep_growth (input : List RawGate) (prior : List ℕ) (g : RawGate) :
    (encList encNat (cappedFormalStep input prior g)).length ≤
      (encList encNat prior).length + (2*input.length+3) := by
  have hlt : min (2^input.length) (rawFormalGate prior g) < 2^(input.length+1) :=
    lt_of_le_of_lt (Nat.min_le_left _ _) (by
      rw [pow_succ]
      have hp := Nat.two_pow_pos input.length
      omega)
  have hs := Nat.size_le.mpr hlt
  have hs' : (min (2^input.length) (rawFormalGate prior g)).bits.length ≤ input.length+1 := by
    simpa only [Nat.size_eq_bits_len] using hs
  simp only [cappedFormalStep,encList_append,encList_cons,encList_nil,List.length_append,
    length_frame,encNat_apply,List.length_nil]
  omega

lemma native_rawFormalDegrees : ComputableTidilyInPolyTime rawFormalDegrees
    (encList encRawGate) (encList encNat) := by
  apply foldlWithInput_of_bounded_growth (growth:=fun q : List RawGate => 2*q.length+3)
    (const ([] : List ℕ)) ⟨id',native_cappedFormalStep,inferInstance,inferInstance⟩
  refine ⟨PolyBounded.of_forall_le 5 1 ?_,?_⟩
  · intro q
    have hh := length_le_length_encList encRawGate q
    simp only [pow_one]
    omega
  · intro q prior g _
    exact cappedFormalStep_growth q prior g

lemma rawFormalGate_of_gate {n : ℕ} (prior : List ℕ) (g : ArithmeticGate n) :
    rawFormalGate prior g.raw = gateFormalDegree prior g := by
  cases g <;> simp [ArithmeticGate.raw,rawVariable,rawConstant,rawOperation,
    rawFormalGate,gateFormalDegree]

lemma cappedFormal_fold_eq {n : ℕ} (all : List (ArithmeticGate n))
    (gs : List (ArithmeticGate n)) (prior : List ℕ) (k : ℕ)
    (hLength : k+gs.length ≤ all.length)
    (hPrior : ∀ d ∈ prior,d ≤ 2^k) :
    (gs.map ArithmeticGate.raw).foldl (cappedFormalStep (all.map ArithmeticGate.raw)) prior =
      gs.foldl (fun xs g=>xs++[gateFormalDegree xs g]) prior := by
  induction gs generalizing prior k with
  | nil => rfl
  | cons g gs ih =>
    have hg : gateFormalDegree prior g ≤ 2^(k+1) := by
      have hh := gateFormalDegree_le_double prior (2^k) (by have hp:=Nat.two_pow_pos k; omega) hPrior g
      simpa [pow_succ,Nat.mul_comm] using hh
    have hCap : gateFormalDegree prior g ≤ 2^all.length :=
      hg.trans (Nat.pow_le_pow_right (by decide) (by simp only [List.length_cons] at hLength;omega))
    have hStep : cappedFormalStep (all.map ArithmeticGate.raw) prior g.raw =
        prior++[gateFormalDegree prior g] := by
      simp only [cappedFormalStep,List.length_map,rawFormalGate_of_gate,min_eq_right hCap]
    simp only [List.map_cons,List.foldl_cons,hStep]
    apply ih (k:=k+1)
    · simp only [List.length_cons] at hLength
      omega
    · intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact (hPrior d hd).trans (Nat.pow_le_pow_right (by decide) (by omega))
      · have heq : d=gateFormalDegree prior g := by simpa using hd
        rw [heq]
        exact hg

lemma rawFormalDegrees_of_circuit {n : ℕ} (C : ArithmeticCircuit n) :
    rawFormalDegrees C.raw.2.1 = formalDegrees C := by
  change (C.gates.map ArithmeticGate.raw).foldl
    (cappedFormalStep (C.gates.map ArithmeticGate.raw)) [] = _
  exact cappedFormal_fold_eq C.gates C.gates [] 0 (by omega) (by simp)

end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma circuit_formal_degree_metadata_proof :
    ∃ (degrees : RawCircuit → List ℕ) (output : RawCircuit × ℕ → ℕ)
      (bound : RawCircuit → ℕ),
      ComputableTidilyInPolyTime degrees encRawCircuit (encList encNat) ∧
      ComputableTidilyInPolyTime output (encPair encRawCircuit encNat) encNat ∧
      ComputableTidilyInPolyTime bound encRawCircuit encNat ∧
      (∀ q,bound q=2^(q.2.1.length+1)) ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n),
        degrees C.raw=formalDegrees C ∧
        (∀ j : Fin C.outputs.length,output (C.raw,j.val)=max 1 (outputFormalDegree C j)) ∧
        (∀ j : Fin C.outputs.length,output (C.raw,j.val) ≤ bound C.raw) := by
  let degrees : RawCircuit → List ℕ:=fun q=>rawFormalDegrees q.2.1
  let output : RawCircuit × ℕ → ℕ:=fun q=>
    max 1 (((degrees q.1)[((q.1.2.2)[q.2]?).getD 0]?).getD 0)
  let bound : RawCircuit → ℕ:=fun q=>2^(q.2.1.length+1)
  have hq:=id' (encIn:=encRawCircuit)
  have hDegrees : ComputableTidilyInPolyTime degrees encRawCircuit (encList encNat):=
    native_rawFormalDegrees.comp hq.snd'.fst'
  have hbound : ComputableTidilyInPolyTime bound encRawCircuit encNat:=
    binary_two_pow.comp ((ComputableTidilyInDegree.unary_succ.computableTidilyInPolyTime.comp ((length_list encRawGate).comp hq.snd'.fst')))
  have hx:=fst encRawCircuit encNat
  have hi:=snd encRawCircuit encNat
  have hw:=listGetD_binary (encA:=encNat) 0 hx.snd'.snd' hi
  have hv:=listGetD_binary (encA:=encNat) 0 (hDegrees.comp hx) hw
  have hOutput : ComputableTidilyInPolyTime output (encPair encRawCircuit encNat) encNat:=by
    apply (ite_decide (binary_le' (const 1) hv) hv (const 1)).of_enc_eq
    intro q
    simp only [Function.comp_apply,List.getD_eq_getElem?_getD]
    by_cases hh : 1 ≤ ((degrees q.1)[((q.1.2.2)[q.2]?).getD 0]?).getD 0
    · simp only [output,if_pos hh,max_eq_right hh]
    · simp only [output,if_neg hh,max_eq_left (by omega :
        ((degrees q.1)[((q.1.2.2)[q.2]?).getD 0]?).getD 0 ≤ 1)]
  refine ⟨degrees,output,bound,hDegrees,hOutput,hbound,fun _=>rfl,?_⟩
  intro n C
  have hDegreesValue : degrees C.raw=formalDegrees C:=rawFormalDegrees_of_circuit C
  refine ⟨hDegreesValue,?_,?_⟩
  · intro j
    dsimp only [output]
    rw [hDegreesValue]
    simp only [ArithmeticCircuit.raw,List.getElem?_eq_getElem j.isLt,
      Option.getD_some,outputFormalDegree,Fin.getElem_fin]
  · intro j
    have ho : output (C.raw,j.val)=max 1 (outputFormalDegree C j) := by
      dsimp only [output]
      rw [hDegreesValue]
      simp only [ArithmeticCircuit.raw,List.getElem?_eq_getElem j.isLt,
        Option.getD_some,outputFormalDegree,Fin.getElem_fin]
    rw [ho]
    change max 1 (outputFormalDegree C j) ≤ 2^((C.gates.map ArithmeticGate.raw).length+1)
    rw [List.length_map]
    apply max_le
    · exact Nat.one_le_pow _ _ (by omega)
    · exact (outputFormalDegree_le_exponential C j).trans
        (Nat.pow_le_pow_right (by decide) (by omega))

end APSCounting893.Main
end Component_2

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution :
    ∃ (degrees : RawCircuit → List ℕ) (output : RawCircuit × ℕ → ℕ)
      (bound : RawCircuit → ℕ),
      ComputableTidilyInPolyTime degrees encRawCircuit (encList encNat) ∧
      ComputableTidilyInPolyTime output (encPair encRawCircuit encNat) encNat ∧
      ComputableTidilyInPolyTime bound encRawCircuit encNat ∧
      (∀ q,bound q=2^(q.2.1.length+1)) ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n),
        degrees C.raw=formalDegrees C ∧
        (∀ j : Fin C.outputs.length,output (C.raw,j.val)=max 1 (outputFormalDegree C j)) ∧
        (∀ j : Fin C.outputs.length,output (C.raw,j.val) ≤ bound C.raw) := by
  exact circuit_formal_degree_metadata_proof
