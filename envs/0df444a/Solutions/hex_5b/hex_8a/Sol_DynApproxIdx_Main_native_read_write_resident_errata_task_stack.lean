-- Prove2me | solution 1 for DynApproxIdx.Main.native_read_write_resident_errata_task_stack
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:40:20.94377+00:00
-- url     : https://prove2.me/submissions/2ad2d404-d947-4de9-a98e-bb439abbcadd

import Definitions.hex_53.hex_52.Def_DynApproxIdx_Main_NativeErrataResidentTaskStack
import Theorems.hex_ad.hex_8f.Thm_DynApproxIdx_Main_native_push_pop_errata_catalog_tasks

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataResidentTaskStack DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeErrataTaskStackIO (Job fields layout slot)

private theorem topAt (top : Resident) (stack : List Resident) : (top::stack).reverse[stack.length]?=some top := by
  rw [List.reverse_cons,List.getElem?_append_right (by simp)]
  simp

private theorem tailAt (top : Resident) (stack : List Resident) {i : ℕ} {x : Resident} (found : stack.reverse[i]?=some x) :
    (top::stack).reverse[i]?=some x := by
  rw [List.reverse_cons,List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).choose]
  exact found

private theorem above (base i j : ℕ) (lo : 128 ≤ base) : 128 ≤ slot base i+j := by unfold slot;omega

theorem solution : NativeErrataResidentTaskStack.Spec := by
  constructor
  · intro R base frame top stack s regs low fit frameFit data vals
    obtain ⟨d,run,final,values,di,doo,hold⟩:=native_push_pop_errata_catalog_tasks.1 R base stack.length frame
      (descriptor top) s regs low fit frameFit (data stack.length top (topAt top stack)) vals
    have high (j : ℕ) (hj : 128 ≤ j) : d.mem j=s.mem j := by
      apply hold
      simp [NativeErrataTaskStackIO.controls]
      omega
    refine ⟨d,run,final,values,?_,di,doo,high⟩
    intro i x atRow j jb
    exact (high _ (above base i j low)).trans (data i x (tailAt top stack atRow) j jb)
  · intro R base frame top stack s regs low fit frameFit data source vals
    obtain ⟨d,run,final,values,di,doo,hold⟩:=native_push_pop_errata_catalog_tasks.2.1 R base stack.length frame
      (descriptor top) s regs low fit frameFit source vals
    have high (j : ℕ) (hj : 128 ≤ j) (out : j < slot base stack.length ∨ slot base (top::stack).length ≤ j) :
        d.mem j=s.mem j := hold j (by omega) (by omega) out
    refine ⟨d,run,final,?_,di,doo,high⟩
    intro i x atRow
    have lt : i < stack.length+1 := by
      have h := (List.getElem?_eq_some_iff.mp atRow).choose
      simpa only [List.length_reverse,List.length_cons] using h
    by_cases earlier : i < stack.length
    · have h : stack.reverse[i]?=some x := by
        rwa [List.reverse_cons,List.getElem?_append_left (by simpa using earlier)] at atRow
      intro j jb
      have count : j < 6 := jb
      have outside : slot base i+j < slot base stack.length := by unfold slot;omega
      exact (high _ (above base i j low) (Or.inl outside)).trans (data i x h j jb)
    · have last : i=stack.length := by omega
      subst i
      have same : top=x := Option.some.inj ((topAt top stack).symm.trans atRow)
      subst x
      exact values
