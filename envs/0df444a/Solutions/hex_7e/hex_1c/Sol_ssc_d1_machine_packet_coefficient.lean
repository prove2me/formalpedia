-- Prove2me | solution 1 for ssc_d1_machine_packet_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:10:07.726142+00:00
-- url     : https://prove2.me/submissions/10092065-9ad4-4c26-9334-1d454603086e

import Definitions.hex_59.hex_c0.Def_SscPacketCounter
import Theorems.hex_24.hex_9e.Thm_ssc_tm_native_assignment_fold
import Theorems.hex_fa.hex_43.Thm_ssc_d1_machine_packet_choice
import Theorems.hex_c2.hex_1d.Thm_ssc_d1_packet_chunk_sum
import Theorems.hex_6e.hex_c5.Thm_ssc_d1_packet_coefficient_array

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode Ssc.StackCode.Workflow
open Ssc.D1.WordRing Ssc.D1.WordPlan Ssc.D1.CoefficientProgram Ssc.D1.PacketTerm Ssc.D1.PacketCallback
open OAI.Algorithms.SubexponentialSAT

private theorem totalValue {A R : Type} [CommRing R] {m : ℕ} (ops : RingCode A) (one : A) (read : A→R)
    (alg : ops.Correct read) (unit : read one=1) (rows : List (PacketRow A m)) (bits : List Bool)
    (target : Vector ℕ m) (dw : ℕ) (space_ : m+1≤2^dw) :
    let W := rows.length*dw
    let old := rows.map (PacketSweep.readPair ops one bits read)
    let term := fun j=>ChunkChoice.contribution old dw (ChunkChoice.digits W j) target.get
    (Finset.range (2^W)).sum term=read (ops.coefficient one (rows.map (ops.readRow one bits)) target) := by
  dsimp only
  let W := rows.length*dw
  let old := rows.map (PacketSweep.readPair ops one bits read)
  let term := fun j=>ChunkChoice.contribution old dw (ChunkChoice.digits W j) target.get
  change (Finset.range (2^W)).sum term=_
  let sumAt := fun (length : ℕ)=>(Finset.range (2^(length*dw))).sum
    (fun j=>ChunkChoice.contribution old dw (ChunkChoice.digits (length*dw) j) target.get)
  have exactSum : sumAt old.length=packetCoeff old target.get :=
    (Fin.sum_univ_eq_sum_range (fun j=>ChunkChoice.contribution old dw (ChunkChoice.digits (old.length*dw) j) target.get) _).symm.trans
      (ssc_d1_packet_chunk_sum old target.get dw space_)
  have count : old.length=rows.length := by simp [old]
  change sumAt rows.length=_
  rw [←count,exactSum,ssc_d1_packet_coefficient_array ops one read alg unit,List.map_map]
  rfl

private theorem callbackCost {v} (K : Kernel v) : ∃ D : ℕ, ∀ B s, 2≤B → Fits s B → (PacketCallback.body K).proc.bound s≤B^D := by
  obtain ⟨p,h⟩ := PacketCallback.polynomial K
  obtain ⟨D,e⟩ := p.power
  exact ⟨D,fun B s hn good=>(h B s hn good).1.trans (e B hn)⟩

/-- The packet coefficient computation is a fixed, callable machine. Its peak stack length
is polynomial in the starting word bound, independent of the number of counter settings. -/
theorem solution {v : ℕ} (K : Kernel v) :
    ∃ D E : ℕ, ∀ {w m : ℕ} {A R : Type} [CommRing R] (params : Store v) (ops : RingCode A)
    (codec : TapeCodec A) (one : A) (valid : Implements K params ops codec.write) (fixed : ∀ z,(codec.write z).length=w)
    (read : A→R) (alg : ops.Correct read) (unit : read one=1) (inj : Function.Injective read)
    (bits rest : List Bool) (rows : List (PacketRow A m)) (target : Vector ℕ m) (dw B : ℕ) (s : Store (Scope v)),
    let W := rows.length*dw
    let S := (Scope v+3)*(B+1)+B^D+1
    let P := max S ((Scope v+3)*(B+1)+B^E+1)
    m+1≤2^dw → 2≤B → Fits s B → PacketCounter.Header (w:=w) K params ops codec one bits rest rows target.get dw s →
    (s (fixedPort v 3)).length=W → bitsValue (s (fixedPort v 3))=0 → s (bank v (aux v 18))=codec.write ops.zero →
    ∃ (t : ℕ) (out : Store (Scope v)), t≤(B^D+1+B^E+3)*2^W ∧
      (PacketCounter.evaluator K).Returns P (ListRegisterProgram.wordStore s) t (ListRegisterProgram.wordStore out) ∧
      PacketCounter.Header (w:=w) K params ops codec one bits rest rows target.get dw out ∧ out (bank v (pub v 0))=rest ∧
      out (bank v (aux v 18))=codec.write (ops.coefficient one (rows.map (ops.readRow one bits)) target) := by
  obtain ⟨D,cost⟩ := callbackCost K
  obtain ⟨E,iterate⟩ := ssc_tm_native_assignment_fold (counters v) (Workflow.word (PacketCallback.body K).proc)
  refine ⟨D,E,?_⟩
  intro w m A R _inst params ops codec one valid fixed read alg unit inj bits rest rows target dw B s
  dsimp only
  intro modes enough good start width zero initial
  let W := rows.length*dw
  let S := (Scope v+3)*(B+1)+B^D+1
  let old := rows.map (PacketSweep.readPair ops one bits read)
  let term := fun j=>ChunkChoice.contribution old dw (ChunkChoice.digits W j) target.get
  let inv := fun (j : ℕ) (a : Store (Scope v))=>
    Fits a B ∧ PacketCounter.Header (w:=w) K params ops codec one bits rest rows target.get dw a ∧
    (0<j → a (bank v (pub v 0))=rest) ∧
    ∃ sum : A,a (bank v (aux v 18))=codec.write sum ∧ read sum=(Finset.range j).sum term
  have init : inv 0 s := ⟨good,start,by omega,ops.zero,initial,by simpa using alg.1⟩
  have every (j : ℕ) (a : Store (Scope v)) (_inner : j<2^W) (h : inv j a)
      (sz : (a (counters v 0)).length=W) (rank : bitsValue (a (counters v 0))=j) :
      ∃ (t : ℕ) (b : Store (Scope v)),t≤B^D+1 ∧
        (Workflow.word (PacketCallback.body K).proc).Returns S (ListRegisterProgram.wordStore a) t (ListRegisterProgram.wordStore b) ∧
        b (counters v 0)=a (counters v 0) ∧ Fits b B ∧ inv (j+1) ((Assignment.advance (counters v)).proc.result b) := by
    obtain ⟨fit,hdr,_cursor,sum,wordSum,sumValue⟩ := h
    let b := (PacketCallback.body K).proc.result a
    let c := (PacketCounter.increment v).proc.result b
    let word := a (fixedPort v 3)
    have length : word.length=W := sz
    have num : bitsValue word=j := rank
    have bitsWord : word=ChunkChoice.digits W j := by rw [←length,←num]; exact (ChunkChoice.reencode word).symm
    obtain ⟨next,fr,cursor,encoded,added⟩ := ssc_d1_machine_packet_choice K params ops codec one valid fixed read alg unit inj
      bits rest word rows target.get dw sum a hdr.frame hdr.rowsWord hdr.targetWord hdr.count rfl length hdr.width hdr.cap wordSum
    have nextHead := PacketCounter.preserve K params ops codec one bits rest rows target.get dw a hdr fr
    have unchanged : b (counters v 0)=a (counters v 0) := (PacketCallback.body K).frame _ (fixedFree K 3) a
    have safeB : Fits b B := PacketCallback.stable K B a enough fit
    have safeC : Fits c B := Allocation.growth (counters v) WordCounter.stable B b enough safeB
    have price := cost B a enough fit
    have stack := packedSize a fit
    obtain ⟨t,tt,call⟩ := wordReturns (PacketCallback.body K).proc a (B:=S) (by dsimp only [S]; omega)
    have newValue : read next=(Finset.range (j+1)).sum term := by
      rw [Finset.sum_range_succ,←sumValue]; change read next=read sum+ChunkChoice.contribution old dw (ChunkChoice.digits W j) target.get
      rw [←bitsWord]; exact added
    exact ⟨t,b,by omega,call,unchanged,safeB,safeC,nextHead,fun _=>(PacketCounter.baseSame b _).trans cursor,
      next,(PacketCounter.baseSame b _).trans encoded,newValue⟩
  obtain ⟨t,out,time_,exec,end_,_done,_reset⟩ := iterate W B S (B^D+1) inv s enough init width zero every
  obtain ⟨_,header,cursor,answer,encoded,result⟩ := end_
  have actual := totalValue ops one read alg unit rows bits target dw modes
  have eq : answer=ops.coefficient one (rows.map (ops.readRow one bits)) target := inj (result.trans actual)
  exact ⟨t,out,time_,exec,header,cursor (Nat.two_pow_pos W),encoded.trans (congrArg codec.write eq)⟩
