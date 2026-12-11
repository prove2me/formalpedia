-- Prove2me | solution 1 for DynApproxIdx.Main.native_faithful_packed_rows
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T14:02:21.999307+00:00
-- url     : https://prove2.me/submissions/6ddeda2c-49ca-4c14-a48d-f07514145b63

import Definitions.hex_e5.hex_7d.Def_DynApproxIdx_Main_NativeFaithfulPackedRows
import Theorems.hex_7b.hex_71.Thm_DynApproxIdx_Main_native_faithful_emitted_row

open DynApproxIdx.Main DynApproxIdx.Main.NativeFaithfulPackedRows
open DynApproxIdx.Main.NumericParsePass (target pack put spells)
open DynApproxIdx.Main.NumericParsePass (Item decode)
open DynApproxIdx.Main.NativeReplacementTree (namedRows entry)
open DynApproxIdx.Main.NativeFaithfulRow (symOf refs)
open DynApproxIdx.Main.NativeFaithfulExtend (vocDec vocName)
open DynApproxIdx.Main.NativeFaithfulEntries (leafOK)

private theorem targetExt (L L' : List ParseSymbol) (item : Item) (sym : ParseSymbol)
    (pre : L <+: L') (h : target L item=some sym) : symOf (vocDec L') item=sym := by
  rcases pre with ⟨tail,rfl⟩
  cases item with
  | keep i =>
    have get : L[i]?=some sym := by simpa [target] using h
    have ext : (L++tail)[i]?=some sym := by
      rw [List.getElem?_append_left ((List.getElem?_eq_some_iff.mp get).1)]
      exact get
    simp [symOf,vocDec,List.getElem?_append_left ((List.getElem?_eq_some_iff.mp get).1),get]
  | make key =>
    cases key with
    | letter a =>
      simp [target,decode] at h
      simpa [symOf] using h
    | power i n =>
      simp only [target,decode] at h
      cases hi : L[i]? with
      | none => simp [hi] at h
      | some x =>
        simp only [hi,Option.map_some] at h
        injection h with hs
        subst sym
        have ext : (L++tail)[i]?=some x := by
          rw [List.getElem?_append_left ((List.getElem?_eq_some_iff.mp hi).1)]
          exact hi
        have v : vocDec (L++tail) i=x := by simp [vocDec,ext]
        simp [symOf,v]
    | pair i j =>
      simp only [target,decode] at h
      cases hi : L[i]? with
      | none => simp [hi] at h
      | some x =>
        cases hj : L[j]? with
        | none => simp [hi,hj] at h
        | some y =>
          simp only [hi,hj,Option.map_some] at h
          injection h with hs
          subst sym
          have extI : (L++tail)[i]?=some x := by
            rw [List.getElem?_append_left ((List.getElem?_eq_some_iff.mp hi).1)];exact hi
          have extJ : (L++tail)[j]?=some y := by
            rw [List.getElem?_append_left ((List.getElem?_eq_some_iff.mp hj).1)];exact hj
          have vi : vocDec (L++tail) i=x := by simp [vocDec,extI]
          have vj : vocDec (L++tail) j=y := by simp [vocDec,extJ]
          simp [symOf,vi,vj]

theorem solution : NativeFaithfulPackedRows.Spec := by
  intro op L L' t rs
  induction rs generalizing t with
  | nil =>
    intro ss width side nd nd' pre sem spell widths flags r hr
    simp [namedRows] at hr
  | cons item rest ih =>
    intro ss width side nd nd' pre sem spell widths flags r hr
    cases ss with
    | nil => cases sem
    | cons sym ss =>
      cases sem with
      | cons hitem hrest =>
        change List.Forall₂ (fun i a=>L'[i]?=some a) ((put t item).1::(pack (put t item).2 rest).1) (sym::ss) at spell
        cases spell with
        | cons hid hspells =>
          have hidx : (put t item).1<L'.length := (List.getElem?_eq_some_iff.mp hid).1
          have symId : vocDec L' (put t item).1=sym := by simp [vocDec,hid]
          have symItem : symOf (vocDec L') item=sym := targetExt L L' item sym pre hitem
          have widthsItem : ∀ x∈refs item,width x=(vocDec L' x).spell.length := by
            intro x hx
            cases item with
            | keep i =>
              simp [refs] at hx
              subst x
              have hchild : L[i]?=some sym := by simpa [target] using hitem
              have hchild' : L'[i]?=some sym := by
                rcases pre with ⟨tail,rfl⟩
                rw [List.getElem?_append_left ((List.getElem?_eq_some_iff.mp hchild).1)]
                exact hchild
              simpa [vocDec,hchild'] using widths i sym hchild'
            | make key =>
              cases key with
              | letter a => simp [refs] at hx
              | power i n =>
                simp only [refs,List.mem_singleton] at hx
                subst x
                simp only [target,decode] at hitem
                cases hi : L[i]? with
                | none => simp [hi] at hitem
                | some child =>
                  have hi' : L'[i]?=some child := by
                    rcases pre with ⟨tail,rfl⟩
                    rw [List.getElem?_append_left ((List.getElem?_eq_some_iff.mp hi).1)]
                    exact hi
                  simpa [vocDec,hi'] using widths i child hi'
              | pair i j =>
                simp [refs] at hx
                rcases hx with hx|hx
                · subst x
                  simp only [target,decode] at hitem
                  cases hi : L[i]? with
                  | none => simp [hi] at hitem
                  | some child =>
                    have hi' : L'[i]?=some child := by
                      rcases pre with ⟨tail,rfl⟩
                      rw [List.getElem?_append_left ((List.getElem?_eq_some_iff.mp hi).1)]
                      exact hi
                    simpa [vocDec,hi'] using widths i child hi'
                · subst x
                  simp only [target,decode] at hitem
                  cases hi : L[i]? with
                  | none => simp [hi] at hitem
                  | some child =>
                    cases hj : L[j]? with
                    | none => simp [hi,hj] at hitem
                    | some childR =>
                      have hj' : L'[j]?=some childR := by
                        rcases pre with ⟨tail,rfl⟩
                        rw [List.getElem?_append_left ((List.getElem?_eq_some_iff.mp hj).1)]
                        exact hj
                      simpa [vocDec,hj'] using widths j childR hj'
          have sideItem : (side (put t item).1=true ↔ NativeParseInfo.flag op (vocDec L' (put t item).1)=1) := flags _ hidx
          have symRow : vocDec L' (put t item).1=symOf (vocDec L') item := symId.trans symItem.symm
          have headFaith : leafOK op (vocDec L') (vocName L') (entry width side (item,(put t item).1)) :=
            native_faithful_emitted_row op L' width side (item,(put t item).1) nd' hidx symRow widthsItem sideItem
          have hr2 : r=(item,(put t item).1) ∨ r∈namedRows (put t item).2 rest := by
            simpa [namedRows] using hr
          rcases hr2 with heq|hr'
          · subst r
            simpa [entry] using headFaith
          · have tail : ∀ q∈namedRows (put t item).2 rest,
                leafOK op (vocDec L') (vocName L') (entry width side q) :=
              ih (t:= (put t item).2) ss width side nd nd' pre hrest hspells widths flags
            exact tail r hr'
