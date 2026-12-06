-- Prove2me | solution 1 for ssc_d1_packet_coefficient_array
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:53.342037+00:00
-- url     : https://prove2.me/submissions/2c0f8f78-109e-46fb-9ebd-5d0867c54f8d

import Definitions.hex_f9.hex_a1.Def_SscPacketTable
namespace PacketCoefficientProof
private theorem getOfFn {X : Type} {m : ℕ} (f : Fin m→X) (i : Fin m) : (Vector.ofFn f).get i=f i := by
  change (Vector.ofFn f)[i.val]=_
  simp
end PacketCoefficientProof

theorem solution {X R : Type} [CommRing R] {m : ℕ} (ops : Ssc.D1.RingCode X) (one : X) (read : X → R)
    (correct : ops.Correct read) (unit : read one=1) (rows : List (X × Vector X m)) (target : Vector ℕ m) :
    read (ops.coefficient one rows target)=Ssc.D1.packetCoeff
      (rows.map (fun row => (read row.1,fun i : Fin m => read (row.2.get i)))) (fun i=>target.get i) := by
  induction rows generalizing target with
  | nil =>
    simp only [Ssc.D1.RingCode.coefficient,List.map_nil,Ssc.D1.packetCoeff]
    split
    · exact unit
    · exact correct.1
  | cons row rows ih =>
    let decode := fun a : X × Vector X m => (read a.1,fun i : Fin m => read (a.2.get i))
    let constantPart := ops.mul row.1 (ops.coefficient one rows target)
    let smaller := fun i : Fin m => Vector.ofFn (fun j => if j=i then target.get j-1 else target.get j)
    let step := fun (i : Fin m) (tail : X) => if target.get i=0 then tail else
      ops.add (ops.mul (row.2.get i) (ops.coefficient one rows (smaller i))) tail
    let term := fun i : Fin m => if target.get i=0 then 0 else read (row.2.get i) *
      Ssc.D1.packetCoeff (rows.map decode) (fun j => if j=i then target.get j-1 else target.get j)
    have fold (js : List (Fin m)) : read (js.foldr step constantPart)=read constantPart+(js.map term).sum := by
      induction js with
      | nil => simp
      | cons i js hx =>
        rw [List.foldr_cons,List.map_cons,List.sum_cons]
        by_cases zero : target.get i=0
        · simp [step,term,zero,hx]
        · have value : read (ops.coefficient one rows (smaller i))=
              Ssc.D1.packetCoeff (rows.map decode) (fun j => if j=i then target.get j-1 else target.get j) := by
            simpa only [smaller,PacketCoefficientProof.getOfFn] using ih (smaller i)
          change read (if _ then _ else _)=_
          rw [if_neg zero,correct.2.1,correct.2.2.2,value,hx]
          dsimp only [term]
          rw [if_neg zero]
          abel
    have total : ((List.finRange m).map term).sum=Finset.univ.sum term := by
      change ((List.ofFn (id : Fin m → Fin m)).map term).sum=_
      rw [List.map_ofFn]
      exact Fin.sum_ofFn _
    change read ((List.finRange m).foldr step constantPart)=_
    rw [fold,total]
    change read (ops.mul row.1 (ops.coefficient one rows target)) + Finset.univ.sum term=_
    rw [correct.2.2.2,ih]
    rfl
