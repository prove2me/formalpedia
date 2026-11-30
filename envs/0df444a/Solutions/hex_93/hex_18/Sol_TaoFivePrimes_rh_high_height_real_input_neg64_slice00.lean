-- Prove2me | solution 1 for TaoFivePrimes.rh_high_height_real_input_neg64_slice00
-- status  : ACCEPTED   (prove)
-- author  : @raresbuhai
-- created : 2026-10-15T08:31:44.221885+00:00
-- url     : https://prove2.me/submissions/3d6d9225-d599-4354-95ad-ac526c271d17

import Mathlib
import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_58.hex_e4.Def_TaoFivePrimes_RHHighContourInputRRealNeg64
import Definitions.hex_d0.hex_0a.Def_TaoFivePrimes_RHHighContourInputIRealNeg64
import Definitions.hex_97.hex_bf.Def_TaoFivePrimes_RHHighRealSpectrumNeg64
namespace RHHighRealInputNeg64Slice00
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RHHighSequentialContourInput
noncomputable def check (v : List Nat) (start : Nat) : List Nat→List Nat→Bool
  | [],[] => true
  | r::rs,i::is => decide (RHHighContourVector.raw v RHHighFFTArithmeticBase.chirp start=
      ((r:Int)-2^166,(i:Int)-2^166) ∧ r≤2^167 ∧ i≤2^167) && check v (start+1) rs is
  | _,_ => false
lemma sound (v rs is : List Nat) (start j : Nat) (hj:j< rs.length)
    (h:check v start rs is=true) :
    RHHighContourVector.raw v RHHighFFTArithmeticBase.chirp (start+j)=
      ((((rs[j]?).getD 0:Nat):Int)-2^166,(((is[j]?).getD 0:Nat):Int)-2^166) ∧
      ((rs[j]?).getD 0)≤2^167 ∧ ((is[j]?).getD 0)≤2^167 := by
  induction rs generalizing start j is with
  | nil => simp at hj
  | cons r rs ih =>
    cases is with
    | nil => simp [check] at h
    | cons i is =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
      cases j with
      | zero => simpa only [Nat.add_zero,List.getElem?_cons_zero,Option.getD_some] using h.1
      | succ j =>
        have hh:=ih is (start+1) j (by simpa using hj) h.2
        simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.getElem?_cons_succ] using hh
end RHHighSequentialContourInput
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
open RHHighSequentialContourInput
noncomputable def v : List Nat := RHHighRealSpectrumNeg64.rows.flatten
noncomputable def rr (c : Nat) : List Nat := (((RHHighContourInputRRealNeg64.rows[0]?).getD []).drop (16*c)).take 16
noncomputable def ii (c : Nat) : List Nat := (((RHHighContourInputIRealNeg64.rows[0]?).getD []).drop (16*c)).take 16
theorem checked00 : check v 0
 ((RHHighContourInputRRealNeg64.row00.drop 0).take 16) ((RHHighContourInputIRealNeg64.row00.drop 0).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 0).take 16).length=16 := by decide +kernel
theorem checked01 : check v 16
 ((RHHighContourInputRRealNeg64.row00.drop 16).take 16) ((RHHighContourInputIRealNeg64.row00.drop 16).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 16).take 16).length=16 := by decide +kernel
theorem checked02 : check v 32
 ((RHHighContourInputRRealNeg64.row00.drop 32).take 16) ((RHHighContourInputIRealNeg64.row00.drop 32).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 32).take 16).length=16 := by decide +kernel
theorem checked03 : check v 48
 ((RHHighContourInputRRealNeg64.row00.drop 48).take 16) ((RHHighContourInputIRealNeg64.row00.drop 48).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 48).take 16).length=16 := by decide +kernel
theorem checked04 : check v 64
 ((RHHighContourInputRRealNeg64.row00.drop 64).take 16) ((RHHighContourInputIRealNeg64.row00.drop 64).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 64).take 16).length=16 := by decide +kernel
theorem checked05 : check v 80
 ((RHHighContourInputRRealNeg64.row00.drop 80).take 16) ((RHHighContourInputIRealNeg64.row00.drop 80).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 80).take 16).length=16 := by decide +kernel
theorem checked06 : check v 96
 ((RHHighContourInputRRealNeg64.row00.drop 96).take 16) ((RHHighContourInputIRealNeg64.row00.drop 96).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 96).take 16).length=16 := by decide +kernel
theorem checked07 : check v 112
 ((RHHighContourInputRRealNeg64.row00.drop 112).take 16) ((RHHighContourInputIRealNeg64.row00.drop 112).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 112).take 16).length=16 := by decide +kernel
theorem checked08 : check v 128
 ((RHHighContourInputRRealNeg64.row00.drop 128).take 16) ((RHHighContourInputIRealNeg64.row00.drop 128).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 128).take 16).length=16 := by decide +kernel
theorem checked09 : check v 144
 ((RHHighContourInputRRealNeg64.row00.drop 144).take 16) ((RHHighContourInputIRealNeg64.row00.drop 144).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 144).take 16).length=16 := by decide +kernel
theorem checked10 : check v 160
 ((RHHighContourInputRRealNeg64.row00.drop 160).take 16) ((RHHighContourInputIRealNeg64.row00.drop 160).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 160).take 16).length=16 := by decide +kernel
theorem checked11 : check v 176
 ((RHHighContourInputRRealNeg64.row00.drop 176).take 16) ((RHHighContourInputIRealNeg64.row00.drop 176).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 176).take 16).length=16 := by decide +kernel
theorem checked12 : check v 192
 ((RHHighContourInputRRealNeg64.row00.drop 192).take 16) ((RHHighContourInputIRealNeg64.row00.drop 192).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 192).take 16).length=16 := by decide +kernel
theorem checked13 : check v 208
 ((RHHighContourInputRRealNeg64.row00.drop 208).take 16) ((RHHighContourInputIRealNeg64.row00.drop 208).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 208).take 16).length=16 := by decide +kernel
theorem checked14 : check v 224
 ((RHHighContourInputRRealNeg64.row00.drop 224).take 16) ((RHHighContourInputIRealNeg64.row00.drop 224).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 224).take 16).length=16 := by decide +kernel
theorem checked15 : check v 240
 ((RHHighContourInputRRealNeg64.row00.drop 240).take 16) ((RHHighContourInputIRealNeg64.row00.drop 240).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 240).take 16).length=16 := by decide +kernel
theorem checked16 : check v 256
 ((RHHighContourInputRRealNeg64.row00.drop 256).take 16) ((RHHighContourInputIRealNeg64.row00.drop 256).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 256).take 16).length=16 := by decide +kernel
theorem checked17 : check v 272
 ((RHHighContourInputRRealNeg64.row00.drop 272).take 16) ((RHHighContourInputIRealNeg64.row00.drop 272).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 272).take 16).length=16 := by decide +kernel
theorem checked18 : check v 288
 ((RHHighContourInputRRealNeg64.row00.drop 288).take 16) ((RHHighContourInputIRealNeg64.row00.drop 288).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 288).take 16).length=16 := by decide +kernel
theorem checked19 : check v 304
 ((RHHighContourInputRRealNeg64.row00.drop 304).take 16) ((RHHighContourInputIRealNeg64.row00.drop 304).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 304).take 16).length=16 := by decide +kernel
theorem checked20 : check v 320
 ((RHHighContourInputRRealNeg64.row00.drop 320).take 16) ((RHHighContourInputIRealNeg64.row00.drop 320).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 320).take 16).length=16 := by decide +kernel
theorem checked21 : check v 336
 ((RHHighContourInputRRealNeg64.row00.drop 336).take 16) ((RHHighContourInputIRealNeg64.row00.drop 336).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 336).take 16).length=16 := by decide +kernel
theorem checked22 : check v 352
 ((RHHighContourInputRRealNeg64.row00.drop 352).take 16) ((RHHighContourInputIRealNeg64.row00.drop 352).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 352).take 16).length=16 := by decide +kernel
theorem checked23 : check v 368
 ((RHHighContourInputRRealNeg64.row00.drop 368).take 16) ((RHHighContourInputIRealNeg64.row00.drop 368).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 368).take 16).length=16 := by decide +kernel
theorem checked24 : check v 384
 ((RHHighContourInputRRealNeg64.row00.drop 384).take 16) ((RHHighContourInputIRealNeg64.row00.drop 384).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 384).take 16).length=16 := by decide +kernel
theorem checked25 : check v 400
 ((RHHighContourInputRRealNeg64.row00.drop 400).take 16) ((RHHighContourInputIRealNeg64.row00.drop 400).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 400).take 16).length=16 := by decide +kernel
theorem checked26 : check v 416
 ((RHHighContourInputRRealNeg64.row00.drop 416).take 16) ((RHHighContourInputIRealNeg64.row00.drop 416).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 416).take 16).length=16 := by decide +kernel
theorem checked27 : check v 432
 ((RHHighContourInputRRealNeg64.row00.drop 432).take 16) ((RHHighContourInputIRealNeg64.row00.drop 432).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 432).take 16).length=16 := by decide +kernel
theorem checked28 : check v 448
 ((RHHighContourInputRRealNeg64.row00.drop 448).take 16) ((RHHighContourInputIRealNeg64.row00.drop 448).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 448).take 16).length=16 := by decide +kernel
theorem checked29 : check v 464
 ((RHHighContourInputRRealNeg64.row00.drop 464).take 16) ((RHHighContourInputIRealNeg64.row00.drop 464).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 464).take 16).length=16 := by decide +kernel
theorem checked30 : check v 480
 ((RHHighContourInputRRealNeg64.row00.drop 480).take 16) ((RHHighContourInputIRealNeg64.row00.drop 480).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 480).take 16).length=16 := by decide +kernel
theorem checked31 : check v 496
 ((RHHighContourInputRRealNeg64.row00.drop 496).take 16) ((RHHighContourInputIRealNeg64.row00.drop 496).take 16)=true ∧
 ((RHHighContourInputRRealNeg64.row00.drop 496).take 16).length=16 := by decide +kernel
lemma all_checked (c : Nat) (hc:c<32) :
 check v (0+16*c) (rr c) (ii c)=true ∧ (rr c).length=16 := by
 interval_cases c
 · exact checked00
 · exact checked01
 · exact checked02
 · exact checked03
 · exact checked04
 · exact checked05
 · exact checked06
 · exact checked07
 · exact checked08
 · exact checked09
 · exact checked10
 · exact checked11
 · exact checked12
 · exact checked13
 · exact checked14
 · exact checked15
 · exact checked16
 · exact checked17
 · exact checked18
 · exact checked19
 · exact checked20
 · exact checked21
 · exact checked22
 · exact checked23
 · exact checked24
 · exact checked25
 · exact checked26
 · exact checked27
 · exact checked28
 · exact checked29
 · exact checked30
 · exact checked31
end RHHighRealInputNeg64Slice00
theorem solution :
 ∀i:Nat,i<512 →
 RHHighContourVector.raw RHHighRealSpectrumNeg64.rows.flatten RHHighFFTArithmeticBase.chirp (0+i)=
  ((((((RHHighContourInputRRealNeg64.rows[0]?).getD [])[i]?).getD 0:Nat):Int)-2^166,
   (((((RHHighContourInputIRealNeg64.rows[0]?).getD [])[i]?).getD 0:Nat):Int)-2^166) ∧
  ((((RHHighContourInputRRealNeg64.rows[0]?).getD [])[i]?).getD 0)≤2^167 ∧
  ((((RHHighContourInputIRealNeg64.rows[0]?).getD [])[i]?).getD 0)≤2^167 := by
 intro i hi
 have h:=RHHighRealInputNeg64Slice00.all_checked (i/16) (by omega)
 have hh:=RHHighRealInputNeg64Slice00.RHHighSequentialContourInput.sound RHHighRealInputNeg64Slice00.v (RHHighRealInputNeg64Slice00.rr (i/16)) (RHHighRealInputNeg64Slice00.ii (i/16))
  (0+16*(i/16)) (i%16) (by rw[h.2];omega) h.1
 have he:16*(i/16)+i%16=i:=by omega
 simpa only[RHHighRealInputNeg64Slice00.v,RHHighRealInputNeg64Slice00.rr,RHHighRealInputNeg64Slice00.ii,List.getElem?_take,List.getElem?_drop,
  show i%16<16 by omega,if_true,show 0+16*(i/16)+i%16=0+i by omega,he] using hh
