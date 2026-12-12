-- Prove2me | solution 1 for HeilmannLiebCommutators.evalMP_normE
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:07:37.316983+00:00
-- url     : https://prove2.me/submissions/bf737836-68f4-4a15-b285-c3c0814fc969

import Definitions.hex_15.hex_74.Def_HeilmannLiebCommutators_991A0V
import Theorems.hex_af.hex_5a.Thm_HeilmannLiebCommutators_evalMP_addMP
import Theorems.hex_cc.hex_fc.Thm_HeilmannLiebCommutators_evalMP_mulMP
import Theorems.hex_dc.hex_02.Thm_HeilmannLiebCommutators_evalMP_negMP
import Theorems.hex_d9.hex_12.Thm_HeilmannLiebCommutators_evalMP_powMP
import Theorems.hex_1b.hex_69.Thm_HeilmannLiebCommutators_intEq_sound

open HeilmannLiebCommutators

theorem solution (env : Nat → Int) (e : PExpr) :
    evalMP env (normE e) = evalE env e := by
  induction e with
  | c k =>
    simp only [normE, evalE]
    cases hk : intEq k 0 with
    | true =>
      have hk0 : k = 0 := intEq_sound hk
      subst hk0; simp [evalMP]
    | false => simp [evalMP, evalMon]
  | v i => simp [normE, evalMP, evalMon, evalE]
  | add a b iha ihb => simp [normE, evalE, evalMP_addMP, iha, ihb]
  | sub a b iha ihb => simp [normE, evalE, evalMP_addMP, evalMP_negMP, iha, ihb]; omega
  | neg a iha => simp [normE, evalE, evalMP_negMP, iha]
  | mul a b iha ihb => simp [normE, evalE, evalMP_mulMP, iha, ihb]
  | pow a n iha => simp [normE, evalE, evalMP_powMP, iha]
