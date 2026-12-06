-- Prove2me | solution 1 for ssc_d1_ordered_packet_budget
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:20:34.688825+00:00
-- url     : https://prove2.me/submissions/5ea1ca87-59f0-4780-bf2d-f5e60dbad741

import Definitions.hex_c2.hex_69.Def_SscPacketBirth
import Definitions.hex_30.hex_40.Def_SscRecordArity
import Theorems.hex_82.hex_c1.Thm_ssc_d1_packet_record_size
import Theorems.hex_4d.hex_3f.Thm_ssc_d1_packet_mode_width
import Theorems.hex_0d.hex_d6.Thm_ssc_d1_packet_storage_size
import Theorems.hex_d6.hex_fc.Thm_ssc_d1_packet_binary

open Ssc.D1

theorem solution {n left right a d k p s E prec : ℕ}
    (S : PacketBirth.Data left right n a d k p) (key : ChildGeometry.Group.Key (e:=n) (a:=a))
    (inj : Function.Injective S.L.place) (edges : n≤E) (tiles : (2^a)^1000≤s) (bits : p+1≤prec+64*E*s)
    (l r : ℕ) (arities : Fin l ⊕ Fin r→ℕ) (ar : ℕ) :
    (S.record key l r).write.length≤VertexRecord.bitBudget s E prec d k (l+r) ∧
    (S.record key l r).ValidAt arities s (prec+64*E*s) ar := by
  let b := prec+64*E*s
  let w := (k+1)*(d+1)*(p+1)
  let width := (k+1)*(d+1)*b
  let codec := TapeCodec.block d k (p+1)
  have raw := ssc_d1_packet_record_size S.L inj S.ops (fun j=>S.scalar (j:ZMod (2^(p+1)))) S.W S.Q
    S.B.target key S.β (S.ins key) (S.outs key) codec (w:=w) (fun x=>(ssc_d1_packet_binary d k (p+1) 0).2.2 x)
  have channels := ssc_d1_packet_mode_width S.L S.B.target key (S.ins key) (S.outs key)
  have slots : 2^a≤s := (Nat.le_self_pow (by decide : 1000≠0) _).trans tiles
  have co : 2^(S.L.coord.val+1)≤2^a := Nat.pow_le_pow_right (by decide) S.L.coord.isLt
  have incoming := channels.1.trans (Nat.mul_le_mul (co.trans slots) bits)
  have outgoing := channels.2.trans (Nat.mul_le_mul (co.trans slots) bits)
  have rows := (ssc_d1_packet_storage_size S.L inj S.ops (fun j=>S.scalar (j:ZMod (2^(p+1)))) S.W S.Q
    S.B.target key S.β (S.ins key) (S.outs key)).1
  refine ⟨?_,Nat.succ_pos _,(Nat.pow_le_pow_left rows 1000).trans tiles,incoming⟩
  have widthLe : w≤width := Nat.mul_le_mul_left _ bits
  let form := E+1+E*(2*s+1+width)
  let modes := s*b
  have formLe : n+1+n*(2*2^a+1+w)≤form := by dsimp only [form]; gcongr
  change _≤modes at incoming outgoing
  have bnd : p+1≤b := bits
  have envelope : ((TapeCodec.packet codec _).write (S.table key)).length ≤
      modes*(b+1)+(s+1)+s*((2*s+1)+form+modes*width)+(modes+1)+modes*((b+1)+form) :=
    raw.trans (by gcongr)
  change (true::(TapeCodec.natural.write (p+1)++(TapeCodec.natural.write _++
    (TapeCodec.packet codec _).write (S.table key)))).length≤_
  simp only [List.length_cons,List.length_append,TapeCodec.natural_size]
  change _ ≤ (l+r)+3+1+(b+1)+(modes+1)+
    (modes*(b+1)+(s+1)+s*((2*s+1)+form+modes*width)+(modes+1)+modes*((b+1)+form))
  omega
