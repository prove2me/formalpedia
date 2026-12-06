-- Prove2me | solution 1 for ssc_d1_generated_packet_value
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:20:43.19499+00:00
-- url     : https://prove2.me/submissions/7f6dc95a-19d8-4ddd-99ca-3dd455d2f38a

import Definitions.hex_c2.hex_69.Def_SscPacketBirth
import Theorems.hex_c2.hex_27.Thm_ssc_d1_packet_table_evaluation
import Theorems.hex_3b.hex_6c.Thm_ssc_d1_block_points
import Theorems.hex_c9.hex_9d.Thm_ssc_d1_tower_array

open Ssc Ssc.D1

theorem solution {l r n a d k p : ℕ} (S : PacketBirth.Data l r n a d k p)
    (key : ChildGeometry.Group.Key (e:=n) (a:=a)) {f : Polynomial ℤ} (mon : f.Monic) (degree : f.natDegree=d+1)
    (coeff : ∀i : Fin (d+1),S.low.get i=(f.coeff i.val:ZMod (2^(p+1)))) (args : List Bool) :
    let decode := RingCode.decodeTower (d:=d) (t:=k) f (p+1)
    decode (S.ops.packetAt (S.scalar 1) (S.table key) args)=
      S.L.packetScalar (fun e j=>decode (S.W e j)) (fun e t j=>decode (S.Q e t j)) S.B.target S.β key
        (S.L.packetCode S.B.target key args) := by
  let decode := RingCode.decodeTower (d:=d) (t:=k) f (p+1)
  have scalar := (ssc_d1_block_points f d k (p+1) S.low).1
  have unit : decode (S.scalar 1)=1 := (scalar 1).trans (map_one _)
  have numbers (v : ℕ) : decode (S.scalar (v:ZMod (2^(p+1))))=v := (scalar v).trans (map_natCast _ v)
  have ok := (ssc_d1_tower_array mon d k (p+1) degree (Nat.succ_pos _) S.low coeff).1
  exact ssc_d1_packet_table_evaluation S.L S.ops (S.scalar 1) decode ok unit _ numbers S.W S.Q S.B.target
    key S.β (S.ins key) (S.outs key) args
