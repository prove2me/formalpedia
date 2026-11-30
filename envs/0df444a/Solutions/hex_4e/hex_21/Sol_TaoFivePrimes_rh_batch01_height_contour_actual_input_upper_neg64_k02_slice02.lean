-- Prove2me | solution 1 for TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k02_slice02
-- status  : ACCEPTED   (prove)
-- author  : @raresbuhai
-- created : 2026-10-15T22:41:47.362553+00:00
-- url     : https://prove2.me/submissions/b0de98f9-6ac5-4769-8357-e8640d8963c3

import Mathlib
import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_f0.hex_e0.Def_TaoFivePrimes_RHBatch01ContourInputRUpperNeg64K02
import Definitions.hex_42.hex_2d.Def_TaoFivePrimes_RHBatch01ContourInputIUpperNeg64K02
import Definitions.hex_31.hex_ab.Def_TaoFivePrimes_RHBatch01ContourSpectrumUpperNeg64K02
namespace RHBatch01SparseSliceRHBatch01ContourActualInputUpperNeg64K02B02
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RHBatch01SequentialContourInput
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
end RHBatch01SequentialContourInput
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
open RHBatch01SequentialContourInput
noncomputable def v : List Nat := RHBatch01ContourSpectrumUpperNeg64K02.rows.flatten
noncomputable def rr (c : Nat) : List Nat := (((RHBatch01ContourInputRUpperNeg64K02.rows[2]?).getD []).drop (16*c)).take 1
noncomputable def ii (c : Nat) : List Nat := (((RHBatch01ContourInputIUpperNeg64K02.rows[2]?).getD []).drop (16*c)).take 1
theorem checked00 : check v 1024
 ((RHBatch01ContourInputRUpperNeg64K02.row02.drop 0).take 1) ((RHBatch01ContourInputIUpperNeg64K02.row02.drop 0).take 1)=true ∧
 ((RHBatch01ContourInputRUpperNeg64K02.row02.drop 0).take 1).length=1 := by decide +kernel
lemma all_checked (c : Nat) (hc:c<1) :
 check v (1024+16*c) (rr c) (ii c)=true ∧ (rr c).length=1 := by
 interval_cases c
 · exact checked00
end RHBatch01SparseSliceRHBatch01ContourActualInputUpperNeg64K02B02
theorem solution :
 ∀i:Nat,i<1 →
 RHHighContourVector.raw RHBatch01ContourSpectrumUpperNeg64K02.rows.flatten RHHighFFTArithmeticBase.chirp (1024+i)=
  ((((((RHBatch01ContourInputRUpperNeg64K02.rows[2]?).getD [])[i]?).getD 0:Nat):Int)-2^166,
   (((((RHBatch01ContourInputIUpperNeg64K02.rows[2]?).getD [])[i]?).getD 0:Nat):Int)-2^166) ∧
  ((((RHBatch01ContourInputRUpperNeg64K02.rows[2]?).getD [])[i]?).getD 0)≤2^167 ∧
  ((((RHBatch01ContourInputIUpperNeg64K02.rows[2]?).getD [])[i]?).getD 0)≤2^167 := by
 intro i hi
 have h:=RHBatch01SparseSliceRHBatch01ContourActualInputUpperNeg64K02B02.all_checked (i/16) (by omega)
 have hh:=RHBatch01SparseSliceRHBatch01ContourActualInputUpperNeg64K02B02.RHBatch01SequentialContourInput.sound RHBatch01SparseSliceRHBatch01ContourActualInputUpperNeg64K02B02.v (RHBatch01SparseSliceRHBatch01ContourActualInputUpperNeg64K02B02.rr (i/16)) (RHBatch01SparseSliceRHBatch01ContourActualInputUpperNeg64K02B02.ii (i/16))
  (1024+16*(i/16)) (i%16) (by rw[h.2];omega) h.1
 have he:16*(i/16)+i%16=i:=by omega
 simpa only[RHBatch01SparseSliceRHBatch01ContourActualInputUpperNeg64K02B02.v,RHBatch01SparseSliceRHBatch01ContourActualInputUpperNeg64K02B02.rr,RHBatch01SparseSliceRHBatch01ContourActualInputUpperNeg64K02B02.ii,List.getElem?_take,List.getElem?_drop,
  show i%16<1 by omega,if_true,show 1024+16*(i/16)+i%16=1024+i by omega,he] using hh
#print axioms solution
