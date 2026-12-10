-- Prove2me | solution 1 for DynApproxIdx.Main.native_errata_slice_copies_exact
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:41:30.491732+00:00
-- url     : https://prove2.me/submissions/dd045d14-e44b-4072-b24d-50a77cf7a578

import Definitions.hex_62.hex_4a.Def_DynApproxIdx_Main_NativeErrataSliceCopies
import Theorems.hex_ce.hex_da.Thm_DynApproxIdx_Main_native_materialize_catalog_slice_window

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataSliceCopies
open DynApproxIdx.Main.NativeCatalogSlice (Slice view)
open DynApproxIdx.Main.NativeCatalogSliceWindow (spell window extent)
open DynApproxIdx.Main.NativeAnchorKeyCompare (oriented endpoint)
set_option maxHeartbeats 1500000

private theorem spellLength (back : Bool) (xs : List Slice) (good : valid back xs) :
    (spell back xs).length=extent xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := good x (List.mem_cons_self ..)
    have width : (view back x).length=x.size := by
      cases back <;> simp only [view,oriented,endpoint,if_true,if_false,Bool.false_eq_true,List.length_take,
        List.length_reverse,List.length_drop] at * <;> omega
    change (view back x++spell back xs).length=x.size+extent xs
    rw [List.length_append,width,ih (fun y mem=>good y (List.mem_cons_of_mem _ mem))]

private theorem catSpell (back : Bool) (u v : List Slice) : spell back (u++v)=spell back u++spell back v := by
  simp [spell,List.flatMap_append]

private theorem appendValid {back : Bool} {u v : List Slice} (hu : valid back u) (hv : valid back v) :
    valid back (u++v) := by
  intro x mem
  rcases List.mem_append.mp mem with left | right
  · exact hu x left
  · exact hv x right

private theorem takeSuffix (xs : List ℕ) (d : ℕ) :
    (xs.drop d).take (xs.length-d)=xs.drop d := by
  rw [←List.length_drop,List.take_length]

theorem solution : NativeErrataSliceCopies.Exact := by
  intro back ref key href hkey d out
  let r := spell back ref
  let w := spell back key
  have refLen : extent ref=r.length := (spellLength back ref href).symm
  have keyLen : extent key=w.length := (spellLength back key hkey).symm
  have semantics := native_materialize_catalog_slice_window.1 back
  have pre := semantics key 0 d (Nat.zero_le _) hkey
  have preSp : spell back (window back key 0 d)=w.take d := by simpa [w] using pre.1
  dsimp only [out]
  rw [refLen,keyLen]
  change ((copies back ref key d r.length w.length).map (spell back) = _) ∧ _ ∧ _
  have expected : ErrataDivergence.copies (spell back ref) (spell back key) =
      let u := w.take d
      match r.drop d,w.drop d with
      | b::_,a::ss => [u++b::a::ss,u++ss,u++b::ss]
      | b::_,[] => [u++[b]]
      | [],_ => [] := rfl
  rw [expected]
  by_cases liveRef : d < r.length
  · have one := semantics ref d (d+1) (by omega) href
    have rPos := List.drop_eq_getElem_cons liveRef
    change r.drop d=r[d]::r.drop (d+1) at rPos
    have oneSp : spell back (window back ref d (d+1))=[r[d]] := by
      rw [one.1,show d+1-d=1 by omega]
      change (r.drop d).take 1=[r[d]]
      rw [rPos]
      rfl
    rw [copies,if_pos liveRef,rPos]
    by_cases liveKey : d < w.length
    · have post := semantics key d w.length (by omega) hkey
      have tail := semantics key (d+1) w.length (by omega) hkey
      have postSp : spell back (window back key d w.length)=w.drop d := post.1.trans (takeSuffix w d)
      have tailSp : spell back (window back key (d+1) w.length)=w.drop (d+1) := tail.1.trans (takeSuffix w (d+1))
      have wPos := List.drop_eq_getElem_cons liveKey
      change w.drop d=w[d]::w.drop (d+1) at wPos
      rw [if_pos liveKey,wPos]
      have postCons := postSp.trans wPos
      refine ⟨?_,?_,?_⟩
      · simp [catSpell,preSp,oneSp,postCons,tailSp,List.append_assoc]
      · intro row mem
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl | rfl
        · exact appendValid (appendValid pre.2.2 one.2.2) post.2.2
        · exact appendValid pre.2.2 tail.2.2
        · exact appendValid (appendValid pre.2.2 one.2.2) tail.2.2
      · have a:=pre.2.1
        have b:=one.2.1
        have c:=post.2.1
        have d:=tail.2.1
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_append]
        omega
    · rw [if_neg liveKey,List.drop_eq_nil_of_le (by omega : w.length ≤ d)]
      refine ⟨by simp [catSpell,preSp,oneSp],?_,?_⟩
      · intro row mem
        have eq := List.mem_singleton.mp mem
        rw [eq]
        exact appendValid pre.2.2 one.2.2
      · have a:=pre.2.1
        have b:=one.2.1
        simp
        omega
  · rw [copies,if_neg liveRef,List.drop_eq_nil_of_le (by omega : r.length ≤ d)]
    simp
