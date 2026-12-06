-- Prove2me | solution 1 for ssc_d1_packet_birth_budget
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:25.718921+00:00
-- url     : https://prove2.me/submissions/87db627f-5d11-4822-b178-8083a31d973f

import Definitions.hex_b9.hex_2b.Def_SscVertexRecords
import Theorems.hex_82.hex_c1.Thm_ssc_d1_packet_record_size
import Theorems.hex_4d.hex_3f.Thm_ssc_d1_packet_mode_width
import Theorems.hex_d6.hex_fc.Thm_ssc_d1_packet_binary


theorem solution {K : Type} [Fintype K] [DecidableEq K] (l r : ℕ) {s E prec n a groups d k v : ℕ}
    (L : Ssc.D1.TileLayout K n a groups) (injective : Function.Injective L.place)
    (low : Vector (ZMod (2^v)) (d+1)) (shift : Ssc.D1.Grid a) (point : Ssc.D1.SampleBlock d k v)
    (g : Fin groups) (key : K) (β : Ssc.D1.ModeCode (L.counts v) v)
    (edges : n≤E) (slots : 2^a≤s) (bits : v≤prec+64*E*s) :
    (Ssc.D1.VertexRecord.fromPacket l r L low shift point g key β).write.length ≤
      Ssc.D1.VertexRecord.bitBudget s E prec d k (l+r) := by
  let b := prec+64*E*s
  let w := (k+1)*(d+1)*v
  let width := (k+1)*(d+1)*b
  let ops := Ssc.D1.RingCode.tower (t:=k) v low
  let scalar := Ssc.D1.RingCode.towerScalar (t:=k) low
  let W := L.matrixCode ops v scalar shift point
  let Q := L.rowCode ops v scalar (fun z => scalar (z:ZMod (2^v))) shift point
  let ins := L.packetInputs v g key
  let outs := L.packetOutputs v g key
  let T := L.numberedPacket ops (fun j=>scalar (j:ZMod (2^v))) W Q g key β
  let codec := Ssc.D1.TapeCodec.block d k v
  have raw := ssc_d1_packet_record_size L injective ops (fun j=>scalar (j:ZMod (2^v))) W Q g key β ins outs codec (w:=w)
    (fun x=>(ssc_d1_packet_binary d k v 0).2.2 x)
  have channels := ssc_d1_packet_mode_width L g key ins outs
  have co : 2^(L.coord.val+1)≤2^a := Nat.pow_le_pow_right (by decide) L.coord.isLt
  have incoming := channels.1.trans (Nat.mul_le_mul (co.trans slots) bits)
  have outgoing := channels.2.trans (Nat.mul_le_mul (co.trans slots) bits)
  have widthLe : w≤width := Nat.mul_le_mul_left _ bits
  have form : n+1+n*(2*2^a+1+w)≤E+1+E*(2*s+1+width) := by gcongr
  let f := E+1+E*(2*s+1+width)
  let modes := s*b
  have bnd : v≤b := bits
  change _≤modes at incoming outgoing
  change _≤f at form
  have envelope :
      ((Ssc.D1.TapeCodec.packet codec _).write T).length ≤ modes*(b+1)+(s+1)+s*((2*s+1)+f+modes*width)+(modes+1)+modes*((b+1)+f) :=
    raw.trans (by
      gcongr)
  change (true::(Ssc.D1.TapeCodec.natural.write v++(Ssc.D1.TapeCodec.natural.write _++
      (Ssc.D1.TapeCodec.packet codec _).write T))).length≤_
  simp only [List.length_cons,List.length_append,Ssc.D1.TapeCodec.natural_size]
  change _ ≤ (l+r)+3+1+(b+1)+(modes+1)+
    (modes*(b+1)+(s+1)+s*((2*s+1)+f+modes*width)+(modes+1)+modes*((b+1)+f))
  omega
