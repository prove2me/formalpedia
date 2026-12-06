-- Prove2me | solution 1 for ssc_d1_stored_packet_precision
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:51.819122+00:00
-- url     : https://prove2.me/submissions/c104d0e3-a2e7-4049-82dc-7d40ad0eef62

import Definitions.hex_3a.hex_31.Def_SscPacketNumbering
import Theorems.hex_c2.hex_27.Thm_ssc_d1_packet_table_evaluation
import Theorems.hex_3b.hex_6c.Thm_ssc_d1_block_points
import Theorems.hex_61.hex_ad.Thm_ssc_d1_block_coordinates
import Theorems.hex_c9.hex_9d.Thm_ssc_d1_tower_array
import Theorems.hex_ff.hex_b4.Thm_ssc_d1_frozen_entry


theorem solution {f : Polynomial ℤ} (mon : f.Monic) (d k p : ℕ) (degree : f.natDegree=d+1) (hp : 0<p)
    (low : Vector (ZMod (2^p)) (d+1)) (coeff : ∀ i : Fin (d+1), low.get i=(f.coeff i.val : ZMod (2^p)))
    {K : Type} [Fintype K] [DecidableEq K] {n a r : ℕ} (L : Ssc.D1.TileLayout K n a r)
    (shift : Ssc.D1.Grid a) (point : Ssc.D1.SampleBlock d k p) (g : Fin r) (packet : K)
    (β : Ssc.D1.ModeCode (L.counts p) p) (args : List Bool) :
    let ops := Ssc.D1.RingCode.tower (t:=k) p low
    let read := Ssc.D1.RingCode.decodeTower (d:=d) (t:=k) f p
    let scalar := Ssc.D1.RingCode.towerScalar (t:=k) low
    let W := L.matrixCode ops p scalar shift point
    let Q := L.rowCode ops p scalar (fun j => scalar (j:ZMod (2^p))) shift point
    let table := L.numberedPacket ops (fun j=>scalar (j:ZMod (2^p))) W Q g packet β
    let result := ops.packetAt (scalar 1) table args
    let original := L.packetScalar (fun e j=>read (W e j)) (fun e t j=>read (Q e t j)) g β packet (L.packetCode g packet args)
    read result=original ∧ ∀ v (j : Fin (k+1)) (i : Fin (d+1)),
      Ssc.D1.towerCoordinate (mon.map _) (k+1) (Ssc.D1.towerTransfer (Ssc.D1.residueHom v) f (k+1)
        (Ssc.D1.freezeEntry mon (k+1) p original)) j.val i.val =
          (((result.get j).get i).val : ZMod (2^v)) := by
  let ops := Ssc.D1.RingCode.tower (t:=k) p low
  let read := Ssc.D1.RingCode.decodeTower (d:=d) (t:=k) f p
  let scalar := Ssc.D1.RingCode.towerScalar (t:=k) low
  let W := L.matrixCode ops p scalar shift point
  let Q := L.rowCode ops p scalar (fun j => scalar (j:ZMod (2^p))) shift point
  let ins := L.packetInputs p g packet
  let outs := L.packetOutputs p g packet
  let T := L.numberedPacket ops (fun j:ℕ=>scalar (j:ZMod (2^p))) W Q g packet β
  let result := ops.packetAt (scalar 1) T args
  let value := L.packetScalar (fun e j=>read (W e j)) (fun e t j=>read (Q e t j)) g β packet (L.packetCode g packet args)
  have scalarEq := (ssc_d1_block_points f d k p low).1
  have unit : read (scalar 1)=1 := (scalarEq 1).trans (map_one _)
  have numbers (j : ℕ) : read (scalar (j:ZMod (2^p)))=j := (scalarEq j).trans (map_natCast _ j)
  have ok := (ssc_d1_tower_array mon d k p degree hp low coeff).1
  have evaluated : read result=value :=
    ssc_d1_packet_table_evaluation L ops (scalar 1) read ok unit _ numbers W Q g packet β ins outs args
  refine ⟨evaluated,?_⟩
  intro v j i
  have di : i.val<f.natDegree := by rw [degree]; exact i.isLt
  have fr := (ssc_d1_frozen_entry mon (by omega) (k+1) p value).2 v j.val j.isLt i.val di
  apply fr.trans
  rw [←evaluated,ssc_d1_block_coordinates mon d k p degree hp result j i]
