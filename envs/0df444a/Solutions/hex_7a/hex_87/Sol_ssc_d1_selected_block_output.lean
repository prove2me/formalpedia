-- Prove2me | solution 1 for ssc_d1_selected_block_output
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:03:54.211279+00:00
-- url     : https://prove2.me/submissions/9c8b8da2-bb12-4d6f-93dc-a622c01e83c0

import Theorems.hex_38.hex_5c.Thm_ssc_d1_block_output
import Theorems.hex_b1.hex_1f.Thm_ssc_d1_modulus_search
import Theorems.hex_39.hex_74.Thm_ssc_d1_word_polynomial


theorem solution (C b : ℕ) (hC : 0<C) (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I)
    (admissible : Ssc.D1.Admissible C b I) :
    ∃ (d k : ℕ) (w : Fin (d+1) → Bool) (mon : (Ssc.D1.wordPolynomial (R:=ℤ) w).Monic)
      (len : I.ell=k+1), d+1=Ssc.D1.extensionDegree C I.s ∧ Ssc.D1.selectModulus (d+1)=some w ∧
      Ssc.D1.blockOutput I entry mon d k len (fun v => Ssc.D1.RingCode.bitVector (p:=v) w)=
        Ssc.D1.record I (Ssc.D1.value I entry) := by
  let e := Ssc.D1.extensionDegree C I.s
  have cs := Nat.mul_pos hC (show 0<I.s from Nat.lt_of_lt_of_le (by decide : 0<2) admissible.1)
  have big : 1<2*(C*I.s)*(I.s+1)+1 := by nlinarith
  have pos : 0<e := Nat.clog_pos (by decide : 1<2) big
  let d := e-1
  let k := I.ell-1
  have ell := admissible.2.2.2.1
  have degreeEq : d+1=e := by dsimp [d]; omega
  have len : I.ell=k+1 := by dsimp [k]; omega
  obtain ⟨w,found,mon,degree,_,irr⟩ := (ssc_d1_modulus_search (d+1) (Nat.succ_pos _)).1
  refine ⟨d,k,w,mon,len,degreeEq,found,?_⟩
  apply ssc_d1_block_output I entry mon irr d k degree len admissible.2.1
  intro v i
  rw [(ssc_d1_word_polynomial (R:=ℤ) w).2.2]
  change (Vector.ofFn (fun j : Fin (d+1) => if w j then (1:ZMod (2^v)) else 0))[i.val]=_
  simp [Ssc.D1.monicDigit,i.isLt]
