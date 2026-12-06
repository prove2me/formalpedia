-- Prove2me | solution 1 for ssc_d1_stored_packet_scan
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:51.852169+00:00
-- url     : https://prove2.me/submissions/35d40f4a-3cf9-46d2-94ce-a3a997b54def

import Definitions.hex_b9.hex_2b.Def_SscVertexRecords
import Definitions.hex_c4.hex_69.Def_SscPacketWords
import Theorems.hex_c8.hex_a9.Thm_ssc_d1_packet_enumeration_time
import Theorems.hex_03.hex_0a.Thm_ssc_d1_reachable_precision_budget
import Theorems.hex_0d.hex_d6.Thm_ssc_d1_packet_storage_size
import Theorems.hex_4d.hex_3f.Thm_ssc_d1_packet_mode_width
import Theorems.hex_6c.hex_7c.Thm_ssc_d1_accepted_plan


theorem solution {f : Polynomial ℤ} (mon : f.Monic) (d k s C : ℕ)
    (low : ∀ v, Vector (ZMod (2^v)) (d+1)) (root : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1))) (prec : ℕ)
    (hs : 1≤s) (edges : root.edges≤C*s) (bits : prec≤C*s)
    {depth G p} (parent : Ssc.D1.FiniteCall mon d k s low root prec depth G p) (P : Ssc.D1.CallPlacement G)
    (chosen : Ssc.D1.greedySchedule s depth G=some P) (guard : 0<p ∧ G.edges*(2*2^P.a-1)<2^(d+1))
    (t : Ssc.D1.Grid P.a) (act : Ssc.D1.activeShift P.u t) (w : Fin (d+1)→Bool) (g : Fin 64)
    (β : Ssc.D1.ModeCode ((P.layout t act).counts (Ssc.D1.nodePrecision P.u G.edges p t)) (Ssc.D1.nodePrecision P.u G.edges p t))
    (key : Fin P.copies × Ssc.D1.Labels P.a 64) :
    let L := P.layout t act
    let v := Ssc.D1.nodePrecision P.u G.edges p t
    let ops := Ssc.D1.RingCode.tower (t:=k) v (low v)
    let scalar := Ssc.D1.RingCode.towerScalar (t:=k) (low v)
    let point := Ssc.D1.RingCode.pointBlock (k:=k) (low v) w
    let W := L.matrixCode ops v scalar t point
    let Q := L.rowCode ops v scalar (fun j=>scalar (j:ZMod (2^v))) t point
    let T := L.numberedPacket ops (fun j=>scalar (j:ZMod (2^v))) W Q g key β
    let width := Ssc.D1.choiceBits T.rows.length T.target.toList.length
    ∃ u, Ssc.HaltsUsing Ssc.assignmentCounter (Ssc.counterInput width) (fun out=>out=[]) u (width+2) ∧
      (u:ℝ)≤(2:ℝ)^((260*(C:ℝ)+57)*(s:ℝ)^(9/10:ℝ)) := by
  let L := P.layout t act
  let v := Ssc.D1.nodePrecision P.u G.edges p t
  let ops := Ssc.D1.RingCode.tower (t:=k) v (low v)
  let scalar := Ssc.D1.RingCode.towerScalar (t:=k) (low v)
  let point := Ssc.D1.RingCode.pointBlock (k:=k) (low v) w
  let W := L.matrixCode ops v scalar t point
  let Q := L.rowCode ops v scalar (fun j=>scalar (j:ZMod (2^v))) t point
  let T := L.numberedPacket ops (fun j=>scalar (j:ZMod (2^v))) W Q g key β
  let ins := L.packetInputs v g key
  let outs := L.packetOutputs v g key
  have qual := ssc_d1_accepted_plan s depth G P chosen
  have small := qual.2.2.2.2.1
  have slots : 2^P.a≤s := (Nat.le_self_pow (by decide : 1000≠0) _).trans small
  have count : T.rows.length≤2^P.a := (ssc_d1_packet_storage_size L P.injective ops (fun j=>scalar (j:ZMod (2^v))) W Q g key β ins outs).1
  have localModes := (ssc_d1_packet_mode_width L g key ins outs).1
  have addr : 2^(L.coord.val+1)≤2^P.a := Nat.pow_le_pow_right (by decide) L.coord.isLt
  have next := Ssc.D1.FiniteCall.next parent P chosen guard t act w g β
  have child := (ssc_d1_reachable_precision_budget mon d k s low root prec next).2
  change v+_≤prec+64*root.edges*s at child
  have cap : v≤C*s+64*(C*s)*s := by
    have q := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 64 edges)
    omega
  have modeLimit : T.target.toList.length≤s*(C*s+64*(C*s)*s) := by
    rw [Vector.length_toList]
    exact localModes.trans (Nat.mul_le_mul (addr.trans slots) cap)
  exact ssc_d1_packet_enumeration_time C s T.rows.length T.target.toList.length hs ((Nat.pow_le_pow_left count _).trans small) modeLimit
