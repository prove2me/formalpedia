-- Prove2me | solution 1 for TaoFivePrimes.rh_high_height_vertical_evaluation_right
-- status  : ACCEPTED   (prove)
-- author  : @raresbuhai
-- created : 2026-10-15T12:56:58.082753+00:00
-- url     : https://prove2.me/submissions/049e6189-b821-4033-852f-85899dbd353d

import Mathlib
import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_17.hex_94.Def_TaoFivePrimes_RHHighVerticalCenterValuesRight
import Definitions.hex_5d.hex_d9.Def_TaoFivePrimes_RHHighVerticalJetsRight
import Theorems.hex_d4.hex_a7.Thm_TaoFivePrimes_rh_high_height_vertical_center_eval_right_block00
import Theorems.hex_b1.hex_34.Thm_TaoFivePrimes_rh_high_height_vertical_center_eval_right_block01
import Theorems.hex_d1.hex_0d.Thm_TaoFivePrimes_rh_high_height_vertical_center_eval_right_block02
import Theorems.hex_f9.hex_c8.Thm_TaoFivePrimes_rh_high_height_vertical_center_eval_right_block03
import Theorems.hex_29.hex_5c.Thm_TaoFivePrimes_rh_high_height_vertical_center_eval_right_block04
import Theorems.hex_f9.hex_69.Thm_TaoFivePrimes_rh_high_height_vertical_center_eval_right_block05
import Theorems.hex_68.hex_fd.Thm_TaoFivePrimes_rh_high_height_vertical_center_eval_right_block06
import Theorems.hex_60.hex_85.Thm_TaoFivePrimes_rh_high_height_vertical_center_eval_right_block07
import Theorems.hex_04.hex_d4.Thm_TaoFivePrimes_rh_high_height_vertical_center_eval_right_block08
namespace RHHighVerticalEvaluationRight
lemma map_at {α : Type} (f : Nat→α) (d : α) (N i : Nat) (hi:i<N) :
 (((List.range N).map f)[i]?).getD d=f i := by
 rw[List.getElem?_eq_getElem (by simp only[List.length_map,List.length_range];exact hi),Option.getD_some,
  List.getElem_map,List.getElem_range]
end RHHighVerticalEvaluationRight
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem solution (j k : Nat) (hj:j≤128) (hk:k<8) :
 let p:=RHHighVerticalCenter.evaluate RHHighVerticalCenterValuesRight.values j k
 (p.1/(2:Int)^48,p.2/(2:Int)^48)=RHHighContourVector.decode
  (((((RHHighVerticalJetsRight.rows)[(8*j+k)/512]?).getD [])[((8*j+k)%512)]?).getD 0) := by
 let b:=j/16
 let i:=j%16
 have hb:b<9:=by dsimp[b];omega
 have he:16*b+i=j:=by dsimp[b,i];omega
 interval_cases b
 · have hi:i<16:=by dsimp[i] at *;omega
   have h:=TaoFivePrimes.rh_high_height_vertical_center_eval_right_block00
   have hh:=congrArg (fun xs:List (List (Int×Int))=>(((xs[i]?).getD [])[k]?).getD (0,0)) h
   simp only[RHHighVerticalEvaluationRight.map_at _ _ 16 i hi,RHHighVerticalEvaluationRight.map_at _ _ 8 k hk] at hh
   have he':0+i=j:=by omega
   rw[he'] at hh
   exact hh
 · have hi:i<16:=by dsimp[i] at *;omega
   have h:=TaoFivePrimes.rh_high_height_vertical_center_eval_right_block01
   have hh:=congrArg (fun xs:List (List (Int×Int))=>(((xs[i]?).getD [])[k]?).getD (0,0)) h
   simp only[RHHighVerticalEvaluationRight.map_at _ _ 16 i hi,RHHighVerticalEvaluationRight.map_at _ _ 8 k hk] at hh
   have he':16+i=j:=by omega
   rw[he'] at hh
   exact hh
 · have hi:i<16:=by dsimp[i] at *;omega
   have h:=TaoFivePrimes.rh_high_height_vertical_center_eval_right_block02
   have hh:=congrArg (fun xs:List (List (Int×Int))=>(((xs[i]?).getD [])[k]?).getD (0,0)) h
   simp only[RHHighVerticalEvaluationRight.map_at _ _ 16 i hi,RHHighVerticalEvaluationRight.map_at _ _ 8 k hk] at hh
   have he':32+i=j:=by omega
   rw[he'] at hh
   exact hh
 · have hi:i<16:=by dsimp[i] at *;omega
   have h:=TaoFivePrimes.rh_high_height_vertical_center_eval_right_block03
   have hh:=congrArg (fun xs:List (List (Int×Int))=>(((xs[i]?).getD [])[k]?).getD (0,0)) h
   simp only[RHHighVerticalEvaluationRight.map_at _ _ 16 i hi,RHHighVerticalEvaluationRight.map_at _ _ 8 k hk] at hh
   have he':48+i=j:=by omega
   rw[he'] at hh
   exact hh
 · have hi:i<16:=by dsimp[i] at *;omega
   have h:=TaoFivePrimes.rh_high_height_vertical_center_eval_right_block04
   have hh:=congrArg (fun xs:List (List (Int×Int))=>(((xs[i]?).getD [])[k]?).getD (0,0)) h
   simp only[RHHighVerticalEvaluationRight.map_at _ _ 16 i hi,RHHighVerticalEvaluationRight.map_at _ _ 8 k hk] at hh
   have he':64+i=j:=by omega
   rw[he'] at hh
   exact hh
 · have hi:i<16:=by dsimp[i] at *;omega
   have h:=TaoFivePrimes.rh_high_height_vertical_center_eval_right_block05
   have hh:=congrArg (fun xs:List (List (Int×Int))=>(((xs[i]?).getD [])[k]?).getD (0,0)) h
   simp only[RHHighVerticalEvaluationRight.map_at _ _ 16 i hi,RHHighVerticalEvaluationRight.map_at _ _ 8 k hk] at hh
   have he':80+i=j:=by omega
   rw[he'] at hh
   exact hh
 · have hi:i<16:=by dsimp[i] at *;omega
   have h:=TaoFivePrimes.rh_high_height_vertical_center_eval_right_block06
   have hh:=congrArg (fun xs:List (List (Int×Int))=>(((xs[i]?).getD [])[k]?).getD (0,0)) h
   simp only[RHHighVerticalEvaluationRight.map_at _ _ 16 i hi,RHHighVerticalEvaluationRight.map_at _ _ 8 k hk] at hh
   have he':96+i=j:=by omega
   rw[he'] at hh
   exact hh
 · have hi:i<16:=by dsimp[i] at *;omega
   have h:=TaoFivePrimes.rh_high_height_vertical_center_eval_right_block07
   have hh:=congrArg (fun xs:List (List (Int×Int))=>(((xs[i]?).getD [])[k]?).getD (0,0)) h
   simp only[RHHighVerticalEvaluationRight.map_at _ _ 16 i hi,RHHighVerticalEvaluationRight.map_at _ _ 8 k hk] at hh
   have he':112+i=j:=by omega
   rw[he'] at hh
   exact hh
 · have hi:i<1:=by dsimp[i] at *;omega
   have h:=TaoFivePrimes.rh_high_height_vertical_center_eval_right_block08
   have hh:=congrArg (fun xs:List (List (Int×Int))=>(((xs[i]?).getD [])[k]?).getD (0,0)) h
   simp only[RHHighVerticalEvaluationRight.map_at _ _ 1 i hi,RHHighVerticalEvaluationRight.map_at _ _ 8 k hk] at hh
   have he':128+i=j:=by omega
   rw[he'] at hh
   exact hh
#print axioms solution
