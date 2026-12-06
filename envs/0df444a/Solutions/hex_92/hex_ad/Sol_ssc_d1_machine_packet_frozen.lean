-- Prove2me | solution 1 for ssc_d1_machine_packet_frozen
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:11:41.86643+00:00
-- url     : https://prove2.me/submissions/4b49e80e-0643-4b20-85a1-a9f54d5d78c0

import Definitions.hex_c0.hex_7e.Def_SscPacketConvert
import Theorems.hex_7b.hex_fc.Thm_ssc_d1_machine_packet_value
import Theorems.hex_fa.hex_0c.Thm_ssc_d1_machine_packet_repack
import Theorems.hex_bc.hex_16.Thm_ssc_d1_tower_arithmetic
import Theorems.hex_c9.hex_9d.Thm_ssc_d1_tower_array
import Theorems.hex_21.hex_58.Thm_ssc_d1_tower_decoder_injective
import Theorems.hex_3b.hex_6c.Thm_ssc_d1_block_points

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode Ssc.StackCode.Workflow
open Ssc.D1.PacketTerm Ssc.D1.PacketCallback
open OAI.Algorithms.SubexponentialSAT

/-- Evaluate a serialized packet over its actual coefficient tower and transfer its
frozen result to the precision of the current call. One machine serves every pair of
precisions and every monic modulus. -/
theorem solution : ∃ D : ℕ,
    ∀ {f : Polynomial ℤ} (mon : f.Monic) (d k p q m : ℕ) (dim : f.natDegree=d+1)
    (low : Vector (ZMod (2^(p+1))) (d+1)) (coef : ∀i : Fin (d+1),low.get i=(f.coeff i.val:ZMod (2^(p+1))))
    (T : PacketTable (SampleBlock d k (p+1)) m) (bits rest : List Bool) (s : Store PacketConvert.Size) (B : ℕ),
    let ops := RingCode.tower (t:=k) (p+1) low
    let one := RingCode.towerScalar (t:=k) low 1
    let c := TapeCodec.block d k (p+1)
    let K := CoefficientMachine.tower
    let params := CoefficientMachine.parameters d k (p+1) low
    let value := freezeEntry mon (k+1) (p+1) (RingCode.decodeTower f (p+1) (ops.packetAt one T bits))
    2≤B → Fits s B →
    PacketTerm.Frame (w:=(k+1)*((d+1)*(p+1))) (m:=m) K params ops c one bits ((s ∘ PacketConvert.sub) ∘ bank 139) →
    s (PacketConvert.io 0)=(TapeCodec.packet c m).write T++rest →
    (s (PacketConvert.slots 1)).length=p+1 → (s (PacketConvert.slots 2)).length=q →
    (s (PacketConvert.slots 4)).length=(k+1)*(d+1) →
    ∃ (n : ℕ) (out : Store PacketConvert.Size), n≤B^D*2^(choiceBits T.rows.length m) ∧
      PacketConvert.routine.Returns (B^D) (ListRegisterProgram.wordStore s) n (ListRegisterProgram.wordStore out) ∧
      out (PacketConvert.io 0)=rest ∧ out (PacketConvert.slots 5)=(TapeCodec.block d k q).write
        (RingCode.encodeTower d k mon q (towerTransfer (residueHom q) f (k+1) value)) := by
  obtain ⟨e,compute⟩ := ssc_d1_machine_packet_value CoefficientMachine.tower
  obtain ⟨D,finish⟩ := placedThenRun PacketConvert.sub (PacketValue.routine CoefficientMachine.tower) PacketConvert.close PacketConvert.poly e
  refine ⟨D,?_⟩
  intro f mon d k p q m dim low coef T bits rest s B
  dsimp only
  intro big fit env raw old new_ num
  let ops := RingCode.tower (t:=k) (p+1) low
  let one := RingCode.towerScalar (t:=k) low 1
  let c := TapeCodec.block d k (p+1)
  let params := CoefficientMachine.parameters d k (p+1) low
  let read := RingCode.decodeTower (d:=d) (t:=k) f (p+1)
  let w := (k+1)*((d+1)*(p+1))
  let base := (TapeCodec.residue (p+1)).write
  have width (z : ZMod (2^(p+1))) : (base z).length=p+1 := by simp [base,TapeCodec.residue]
  have fixed (z : SampleBlock d k (p+1)) : (c.write z).length=w :=
    Pointwise.length (Pointwise.words base) (Pointwise.length base width) z
  have unit : read one=1 := ((ssc_d1_block_points f d k (p+1) low).1 1).trans (map_one _)
  have good := (ssc_d1_tower_array mon d k (p+1) dim (Nat.succ_pos p) low coef).1
  obtain ⟨t,o,price,evaluated,_,next,answer⟩ := compute params ops c one
    (ssc_d1_tower_arithmetic d k (p+1) low) fixed read good unit (ssc_d1_tower_decoder_injective mon p d k dim)
    bits rest T (s ∘ PacketConvert.sub) B big (fun i=>fit _) env raw
  obtain ⟨n,ht,run⟩ := finish s o big fit price evaluated
  let u := Allocation.overlay PacketConvert.sub s o
  let a := PacketConvert.seed.proc.result u ∘ PacketConvert.slots
  obtain ⟨src,prec,dst,ambient,count⟩ := PacketConvert.seeds u
  have got (j : WordPlan.Reg) : u (PacketConvert.io j)=o (bank 139 (pub 139 j)) := Allocation.atPort _ s o _
  have kept (i : Fin 11) : u (PacketConvert.slots i)=s (PacketConvert.slots i) :=
    PacketConvert.saved s o (Fin.castAdd 5 i)
  have input : a 0=c.write (ops.packetAt one T bits)++[] := by rw [List.append_nil]; exact src.trans ((got 20).trans answer)
  have old_ : (a 1).length=p+1 := (congrArg List.length (prec.trans (kept 1))).trans old
  have curr : (a 2).length=q := (congrArg List.length (dst.trans (kept 2))).trans new_
  have wide : (a 3).length=q := (congrArg List.length (ambient.trans (kept 2))).trans new_
  have len : (a 4).length=(k+1)*(d+1) := (congrArg List.length (count.trans (kept 4))).trans num
  have recoded := (ssc_d1_machine_packet_repack mon d k (p+1) q dim (Nat.succ_pos p) (ops.packetAt one T bits) []
    a input old_ curr wide len).2
  exact ⟨n,_,ht,run,(PacketConvert.preserved u).trans ((got 0).trans next),(PacketConvert.output u).trans recoded⟩
