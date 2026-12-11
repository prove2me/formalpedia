-- Prove2me | solution 1 for DynApproxIdx.Main.native_faithful_vocabulary_extension
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T11:13:57.752392+00:00
-- url     : https://prove2.me/submissions/ae761993-d96e-4759-a98f-563d1b6a461d

import Definitions.hex_35.hex_b0.Def_DynApproxIdx_Main_NativeFaithfulExtend

open DynApproxIdx.Main DynApproxIdx.Main.NativeFaithfulExtend
open DynApproxIdx.Main.NativeFaithfulEntries (leafOK)

theorem solution : NativeFaithfulExtend.Spec := by
  intro op L L' es pre nd small ok e he
  have hi := small e he
  have dEq : vocDec L' e.2=vocDec L e.2 := by
    obtain ⟨suf,rfl⟩:=pre
    unfold vocDec;rw [List.getElem?_append_left hi]
  obtain ⟨n1,n2,n3⟩:=ok e he
  refine ⟨?_,by rw [dEq];exact n2,by rw [dEq];exact n3⟩
  rw [dEq]
  have hi' : e.2 < L'.length := lt_of_lt_of_le hi pre.length_le
  have get : vocDec L e.2=L'[e.2] := by
    obtain ⟨suf,rfl⟩:=pre
    unfold vocDec;rw [List.getElem?_eq_getElem hi,List.getElem_append_left hi];rfl
  rw [get];unfold vocName
  exact List.Nodup.idxOf_getElem nd _ hi'
