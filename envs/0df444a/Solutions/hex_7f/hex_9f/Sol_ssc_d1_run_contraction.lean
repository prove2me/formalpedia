-- Prove2me | solution 1 for ssc_d1_run_contraction
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:04:25.564227+00:00
-- url     : https://prove2.me/submissions/cdb76cf2-aba5-4d4a-8cef-bc02f516acec

import Theorems.hex_82.hex_ce.Thm_ssc_d1_finite_tree
import Theorems.hex_7a.hex_87.Thm_ssc_d1_selected_block_output
import Theorems.hex_46.hex_c3.Thm_ssc_d1_block_tree
import Theorems.hex_b1.hex_1f.Thm_ssc_d1_modulus_search
import Theorems.hex_39.hex_74.Thm_ssc_d1_word_polynomial


theorem solution (C b : ℕ) (hC : 0<C) (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I)
    (admissible : Ssc.D1.Admissible C b I) :
    Ssc.D1.runContraction C I entry = Ssc.D1.record I (Ssc.D1.value I entry) := by
  obtain ⟨d,k,w,mon,len,dege,found,accurate⟩ := ssc_d1_selected_block_output C b hC I entry admissible
  have dn : Ssc.D1.extensionDegree C I.s-1=d := by omega
  have kn : I.ell-1=k := by omega
  subst d
  subst k
  let d := Ssc.D1.extensionDegree C I.s-1
  let k := I.ell-1
  have ⟨_,degree,wordCoeff⟩ := ssc_d1_word_polynomial (R:=ℤ) w
  obtain ⟨w',picked,_,_,_,irr⟩ := (ssc_d1_modulus_search (d+1) (Nat.succ_pos _)).1
  have same : w'=w := Option.some.inj (picked.symm.trans found)
  subst w'
  let f := Ssc.D1.wordPolynomial (R:=ℤ) w
  let low := fun v => Ssc.D1.RingCode.bitVector (p:=v) w
  have coeff (v) (i : Fin (d+1)) : (low v).get i=(f.coeff i.val : ZMod (2^v)) := by
    rw [wordCoeff]
    change (Vector.ofFn (fun j : Fin (d+1) => if w j then (1:ZMod (2^v)) else 0))[i.val]=_
    have inside : i.val<Ssc.D1.extensionDegree C I.s-1+1 := i.isLt
    simp [Ssc.D1.monicDigit,inside]
  refine Eq.trans ?_ accurate
  unfold Ssc.D1.runContraction Ssc.D1.blockOutput
  dsimp only
  simp only [dif_pos len,found,dif_pos mon]
  rw [ssc_d1_finite_tree mon irr d k degree low coeff _ _ _ _ admissible.2.1,
      ssc_d1_block_tree mon irr d k degree low coeff]
