-- Prove2me | solution 1 for ssc_d1_machine_sample_interpolant
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:11:03.118504+00:00
-- url     : https://prove2.me/submissions/eb7d862e-9e8a-4b34-abf8-7f790740f953

import Definitions.hex_59.hex_8f.Def_SscInterpolantTape
import Theorems.hex_74.hex_f0.Thm_ssc_tm_packed_function
import Theorems.hex_a6.hex_a2.Thm_ssc_d1_packed_interpolant

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction

theorem solution :
    ∃ (q : ℕ) (M : Machine q) (B : ℕ),0<B ∧ ∀ {f : Polynomial ℤ} (mon : f.Monic)
      (irr : Irreducible (f.map (Int.castRingHom (ZMod 2)))) (d k p : ℕ) (dim : f.natDegree=d+1)
      (w : Fin (d+1)→Bool) (coef : ∀j : Fin (d+1),(RingCode.bitVector (p:=p+1) w).get j=(f.coeff j.val:ZMod (2^(p+1))))
      (val : (Fin (d+1)→Bool)→SampleBlock d k (p+1)) (F : Polynomial (modularTower f (k+1) (p+1))),
      F.natDegree<2^(d+1) → (∀z,RingCode.decodeTower f (p+1) (val z)=F.eval (samplePoint f (k+1) (p+1) z)) →
      let low := RingCode.bitVector (p:=p+1) w
      let enc := (TapeCodec.block d k (p+1)).write
      let samples := PivotTable.packed enc (InterpolationMachine.sampleRows low val)
      let word := (packed (![List.ofFn w,natWord (p+1),natWord (k+1),samples] : Store 4)).map Ssc.bit
      ∃ steps≤(word.length+2)^B,HaltsUsing M word (fun out=>out=(RingCode.towerInterpolant low val).flatMap enc)
        steps ((word.length+2)^B) := by
  let f := fun s : Store 4=>InterpolantTape.compute (s 0) (s 1).length (s 2).length (s 3)
  let I : Routine f := InterpolantTape.routine (argument 0) (size (argument 1)) (size (argument 2)) (argument 3)
  obtain ⟨q,M,B,pos,run⟩ := ssc_tm_packed_function I
  refine ⟨q,M,B,pos,?_⟩
  intro pol mon irr d k p dim w coef val F bound ev
  let low := RingCode.bitVector (p:=p+1) w
  let enc := (TapeCodec.block d k (p+1)).write
  let raw := PivotTable.packed enc (InterpolationMachine.sampleRows low val)
  let s : Store 4 := ![List.ofFn w,natWord (p+1),natWord (k+1),raw]
  have fields := InterpolantTape.fields w val
  have real := ssc_d1_packed_interpolant mon irr d k p dim low coef val F bound ev
    (InterpolantTape.bank (List.ofFn w) (p+1) (k+1) raw) (InterpolantTape.params w raw) fields.1 fields.2.1
    fields.2.2.1 fields.2.2.2.1 fields.2.2.2.2.1 fields.2.2.2.2.2
  have eq : f s=(RingCode.towerInterpolant low val).flatMap enc := by
    change InterpolantTape.compute (List.ofFn w) (natWord (p+1)).length (natWord (k+1)).length raw=_
    rw [lengthNat,lengthNat]; exact real
  simpa only [eq] using run s
