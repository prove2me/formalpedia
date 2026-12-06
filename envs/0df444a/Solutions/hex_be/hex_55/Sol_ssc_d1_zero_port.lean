-- Prove2me | solution 1 for ssc_d1_zero_port
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:21.122408+00:00
-- url     : https://prove2.me/submissions/20f2842b-d115-47b1-9692-2ffef68890cc

import Definitions.hex_79.hex_68.Def_SscTiles


theorem solution {R K : Type} [CommRing R] [DecidableEq K] {a n : ℕ}
    (hom : Ssc.D1.dyadicIntegers →+* R) (place : Fin n → K × Fin (2^a))
    (shift : Ssc.D1.Grid a) (z : R) (e j : Fin n) (diff : (place e).1≠(place j).1) :
    Ssc.D1.portWeight hom place shift z e j=0 := by
  let center := Ssc.D1.packetCenter a
  have lift : ∃ P : Polynomial Ssc.D1.dyadicIntegers,
      P.map Ssc.D1.dyadicIntegers.subtype=Ssc.D1.scalarPortShift center shift none := ⟨0,by simp [Ssc.D1.scalarPortShift]⟩
  have nil : Ssc.D1.integralPortShift center shift none=0 := by
    apply Polynomial.map_injective Ssc.D1.dyadicIntegers.subtype Ssc.D1.dyadicIntegers.subtype_injective
    rw [Ssc.D1.integralPortShift,dif_pos lift,lift.choose_spec]
    simp [Ssc.D1.scalarPortShift]
  simp [Ssc.D1.portWeight,Ssc.D1.packedPort,diff,show Ssc.D1.integralPortShift (Ssc.D1.packetCenter a) shift none=0 from nil]
