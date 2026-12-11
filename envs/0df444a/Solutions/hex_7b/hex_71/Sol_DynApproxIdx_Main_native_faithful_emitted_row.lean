-- Prove2me | solution 1 for DynApproxIdx.Main.native_faithful_emitted_row
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T11:29:33.182859+00:00
-- url     : https://prove2.me/submissions/d25a23e0-0933-451c-a757-0531666ea72d

import Definitions.hex_27.hex_e6.Def_DynApproxIdx_Main_NativeFaithfulRow

open DynApproxIdx.Main DynApproxIdx.Main.NativeFaithfulRow
open DynApproxIdx.Main.NativeFaithfulExtend (vocDec vocName)
open DynApproxIdx.Main.NativeReplacementTree (entry)

theorem flagLe (op : FragmentPass) (s : ParseSymbol) : NativeParseInfo.flag op s ≤ 1 := by
  cases op <;> simp [NativeParseInfo.flag] <;> split_ifs <;> omega

theorem solution : NativeFaithfulRow.Spec := by
  intro op L w side r nd hl sym wid sd
  obtain ⟨item,id⟩:=r
  simp only at hl sym wid sd
  have get : vocDec L id=L[id] := by unfold vocDec;rw [List.getElem?_eq_getElem hl];rfl
  have fl := flagLe op (vocDec L id)
  refine ⟨?_,?_,?_⟩
  · show vocName L (vocDec L id)=id
    rw [get];exact List.Nodup.idxOf_getElem nd _ hl
  · show (MeasuredSpliceCompanion.decode (entry w side (item,id)).1).1*(MeasuredSpliceCompanion.decode (entry w side (item,id)).1).2=
      (vocDec L id).spell.length
    have core : NativeReplacementTree.arity (item,id)*NativeReplacementTree.unitWidth w (item,id)=(vocDec L id).spell.length := by
      rw [sym]
      cases item with
      | keep i => simp [NativeReplacementTree.arity,NativeReplacementTree.unitWidth,symOf,refs] at wid ⊢;exact wid
      | make k =>
        cases k with
        | letter a => simp [NativeReplacementTree.arity,NativeReplacementTree.unitWidth,symOf,ParseSymbol.spell]
        | power c n => simp [NativeReplacementTree.arity,NativeReplacementTree.unitWidth,symOf,refs,ParseSymbol.spell] at wid ⊢;first | exact Or.inl wid | rw [wid]
        | pair a b => simp [NativeReplacementTree.arity,NativeReplacementTree.unitWidth,symOf,refs,ParseSymbol.spell] at wid ⊢;rw [wid.1,wid.2]
    unfold entry;split_ifs <;> simpa [MeasuredSpliceCompanion.decode,NativeOrderedLookup.parts] using core
  · show (NativeOrderedLookup.parts (entry w side (item,id)).1).1-1=NativeParseInfo.flag op (vocDec L id)
    unfold entry
    by_cases h : side id=true
    · simp [h,NativeOrderedLookup.parts];exact (sd.mp h).symm
    · simp [h,NativeOrderedLookup.parts]
      have : NativeParseInfo.flag op (vocDec L id)≠1 := fun e=>h (sd.mpr e)
      omega
