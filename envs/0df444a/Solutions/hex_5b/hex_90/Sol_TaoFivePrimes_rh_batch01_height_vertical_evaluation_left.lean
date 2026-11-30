-- Prove2me | solution 1 for TaoFivePrimes.rh_batch01_height_vertical_evaluation_left
-- status  : ACCEPTED   (prove)
-- author  : @raresbuhai
-- created : 2026-10-16T13:29:42.637299+00:00
-- url     : https://prove2.me/submissions/8d15200d-c3bf-4691-9a6a-be69105d5fd0

import Mathlib
import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_59.hex_e6.Def_TaoFivePrimes_RHBatch01VerticalCenterValuesLeft
import Definitions.hex_f7.hex_24.Def_TaoFivePrimes_RHBatch01VerticalJetsLeft
import Theorems.hex_b0.hex_6a.Thm_TaoFivePrimes_rh_batch01_height_vertical_center_eval_left_block00
import Theorems.hex_66.hex_a2.Thm_TaoFivePrimes_rh_batch01_height_vertical_center_eval_left_block01
import Theorems.hex_51.hex_e5.Thm_TaoFivePrimes_rh_batch01_height_vertical_center_eval_left_block02
import Theorems.hex_66.hex_49.Thm_TaoFivePrimes_rh_batch01_height_vertical_center_eval_left_block03
import Theorems.hex_44.hex_2e.Thm_TaoFivePrimes_rh_batch01_height_vertical_center_eval_left_block04
import Theorems.hex_1b.hex_6a.Thm_TaoFivePrimes_rh_batch01_height_vertical_center_eval_left_block05
import Theorems.hex_ef.hex_ee.Thm_TaoFivePrimes_rh_batch01_height_vertical_center_eval_left_block06
import Theorems.hex_f3.hex_28.Thm_TaoFivePrimes_rh_batch01_height_vertical_center_eval_left_block07
import Theorems.hex_0c.hex_68.Thm_TaoFivePrimes_rh_batch01_height_vertical_center_eval_left_block08
namespace RHBatch01VerticalEvaluationLeft
lemma map_at {α : Type} (f : Nat→α) (d : α) (N i : Nat) (hi:i<N) :
 (((List.range N).map f)[i]?).getD d=f i := by
 rw[List.getElem?_eq_getElem (by simp only[List.length_map,List.length_range];exact hi),Option.getD_some,
  List.getElem_map,List.getElem_range]
end RHBatch01VerticalEvaluationLeft
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem solution (j k : Nat) (hj:j≤128) (hk:k<8) :
 let p:=RHBatch01VerticalCenter.evaluate RHBatch01VerticalCenterValuesLeft.values j k
 (p.1/(2:Int)^48,p.2/(2:Int)^48)=RHHighContourVector.decode
  (((((RHBatch01VerticalJetsLeft.rows)[(8*j+k)/512]?).getD [])[((8*j+k)%512)]?).getD 0) := by
 let b:=j/16
 let i:=j%16
 have hb:b<9:=by dsimp[b];omega
 have he:16*b+i=j:=by dsimp[b,i];omega
 interval_cases b
 · have hi:i<16:=by dsimp[i] at *;omega
   have h:=TaoFivePrimes.rh_batch01_height_vertical_center_eval_left_block00
   have hh:=congrArg (fun xs:List (List (Int×Int))=>(((xs[i]?).getD [])[k]?).getD (0,0)) h
   simp only[RHBatch01VerticalEvaluationLeft.map_at _ _ 16 i hi,RHBatch01VerticalEvaluationLeft.map_at _ _ 8 k hk] at hh
   have he':0+i=j:=by omega
   rw[he'] at hh
   exact hh
 · have hi:i<16:=by dsimp[i] at *;omega
   have h:=TaoFivePrimes.rh_batch01_height_vertical_center_eval_left_block01
   have hh:=congrArg (fun xs:List (List (Int×Int))=>(((xs[i]?).getD [])[k]?).getD (0,0)) h
   simp only[RHBatch01VerticalEvaluationLeft.map_at _ _ 16 i hi,RHBatch01VerticalEvaluationLeft.map_at _ _ 8 k hk] at hh
   have he':16+i=j:=by omega
   rw[he'] at hh
   exact hh
 · have hi:i<16:=by dsimp[i] at *;omega
   have h:=TaoFivePrimes.rh_batch01_height_vertical_center_eval_left_block02
   have hh:=congrArg (fun xs:List (List (Int×Int))=>(((xs[i]?).getD [])[k]?).getD (0,0)) h
   simp only[RHBatch01VerticalEvaluationLeft.map_at _ _ 16 i hi,RHBatch01VerticalEvaluationLeft.map_at _ _ 8 k hk] at hh
   have he':32+i=j:=by omega
   rw[he'] at hh
   exact hh
 · have hi:i<16:=by dsimp[i] at *;omega
   have h:=TaoFivePrimes.rh_batch01_height_vertical_center_eval_left_block03
   have hh:=congrArg (fun xs:List (List (Int×Int))=>(((xs[i]?).getD [])[k]?).getD (0,0)) h
   simp only[RHBatch01VerticalEvaluationLeft.map_at _ _ 16 i hi,RHBatch01VerticalEvaluationLeft.map_at _ _ 8 k hk] at hh
   have he':48+i=j:=by omega
   rw[he'] at hh
   exact hh
 · have hi:i<16:=by dsimp[i] at *;omega
   have h:=TaoFivePrimes.rh_batch01_height_vertical_center_eval_left_block04
   have hh:=congrArg (fun xs:List (List (Int×Int))=>(((xs[i]?).getD [])[k]?).getD (0,0)) h
   simp only[RHBatch01VerticalEvaluationLeft.map_at _ _ 16 i hi,RHBatch01VerticalEvaluationLeft.map_at _ _ 8 k hk] at hh
   have he':64+i=j:=by omega
   rw[he'] at hh
   exact hh
 · have hi:i<16:=by dsimp[i] at *;omega
   have h:=TaoFivePrimes.rh_batch01_height_vertical_center_eval_left_block05
   have hh:=congrArg (fun xs:List (List (Int×Int))=>(((xs[i]?).getD [])[k]?).getD (0,0)) h
   simp only[RHBatch01VerticalEvaluationLeft.map_at _ _ 16 i hi,RHBatch01VerticalEvaluationLeft.map_at _ _ 8 k hk] at hh
   have he':80+i=j:=by omega
   rw[he'] at hh
   exact hh
 · have hi:i<16:=by dsimp[i] at *;omega
   have h:=TaoFivePrimes.rh_batch01_height_vertical_center_eval_left_block06
   have hh:=congrArg (fun xs:List (List (Int×Int))=>(((xs[i]?).getD [])[k]?).getD (0,0)) h
   simp only[RHBatch01VerticalEvaluationLeft.map_at _ _ 16 i hi,RHBatch01VerticalEvaluationLeft.map_at _ _ 8 k hk] at hh
   have he':96+i=j:=by omega
   rw[he'] at hh
   exact hh
 · have hi:i<16:=by dsimp[i] at *;omega
   have h:=TaoFivePrimes.rh_batch01_height_vertical_center_eval_left_block07
   have hh:=congrArg (fun xs:List (List (Int×Int))=>(((xs[i]?).getD [])[k]?).getD (0,0)) h
   simp only[RHBatch01VerticalEvaluationLeft.map_at _ _ 16 i hi,RHBatch01VerticalEvaluationLeft.map_at _ _ 8 k hk] at hh
   have he':112+i=j:=by omega
   rw[he'] at hh
   exact hh
 · have hi:i<1:=by dsimp[i] at *;omega
   have h:=TaoFivePrimes.rh_batch01_height_vertical_center_eval_left_block08
   have hh:=congrArg (fun xs:List (List (Int×Int))=>(((xs[i]?).getD [])[k]?).getD (0,0)) h
   simp only[RHBatch01VerticalEvaluationLeft.map_at _ _ 1 i hi,RHBatch01VerticalEvaluationLeft.map_at _ _ 8 k hk] at hh
   have he':128+i=j:=by omega
   rw[he'] at hh
   exact hh
#print axioms solution
