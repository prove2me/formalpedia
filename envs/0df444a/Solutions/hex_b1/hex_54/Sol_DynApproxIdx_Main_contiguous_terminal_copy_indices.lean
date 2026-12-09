-- Prove2me | solution 1 for DynApproxIdx.Main.contiguous_terminal_copy_indices
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:33:51.662901+00:00
-- url     : https://prove2.me/submissions/976ef822-2ca0-4060-8d10-8a6840615752

import Definitions.hex_47.hex_bd.Def_DynApproxIdx_Main_AnchorRowRetirement
open DynApproxIdx.Main DynApproxIdx.Main.TerminalPairs
private theorem labelled {xs ys:List ℕ} {id:ℕ} {p:Point} (h:p∈AnchorCartesianRows.batch xs ys id):p.2.2=id:=by
  obtain ⟨x,_,mq⟩:=List.mem_flatMap.mp h
  obtain ⟨y,_,rfl⟩:=List.mem_map.mp mq
  rfl
private theorem belongs {ids:List ℕ} {A B:ℕ→List ℕ} {p:Point} (h:p∈points ids A B):p.2.2∈ids:=by
  obtain ⟨id,hi,row⟩:=List.mem_flatMap.mp h
  have eq:=labelled (xs:=A id) (ys:=B id) row
  exact eq ▸ hi
private theorem batchSize (xs ys:List ℕ) (id:ℕ):(AnchorCartesianRows.batch xs ys id).length=xs.length*ys.length:=by
  induction xs with
  | nil=>simp [AnchorCartesianRows.batch]
  | cons x xs ih=>simpa [AnchorCartesianRows.batch,Nat.succ_mul,Nat.add_comm] using congrArg (ys.length+·) ih
theorem solution (before after_:List ℕ) (id:ℕ) (A B:ℕ→List ℕ) (left:id∉before) (right:id∉after_) :
    let plane:=points (before++[id]++after_) A B
    let start:=(points before A B).length
    let len:=(A id).length*(B id).length
    (∀i,(∃p,plane[i]?=some p ∧ p.2.2=id) ↔ i∈Set.Ico start (start+len)) ∧
    copyIndices plane id=(List.range len).map (start+·) ∧
    ∀S:Set ℕ, active plane (S \ {id})=active plane S \ Set.Ico start (start+len) := by
  intro plane start len
  let pre:=points before A B
  let mid:=AnchorCartesianRows.batch (A id) (B id) id
  let post:=points after_ A B
  have midlen:mid.length=len:=batchSize .. 
  have form:plane=pre++(mid++post):=by simp [plane,pre,mid,post,points,AnchorCartesianRows.batch]
  have code (i:ℕ):(∃p,plane[i]?=some p ∧ p.2.2=id) ↔ i∈Set.Ico start (start+len):=by
    by_cases h:i<pre.length
    · rw [form,List.getElem?_append_left h]
      have low:i<start:=h
      constructor
      · rintro ⟨p,hp,eq⟩
        have mem:=belongs (List.mem_of_getElem? hp : p∈pre);rw [eq] at mem;exact (left mem).elim
      · intro hh;exact (Nat.not_le_of_lt low hh.1).elim
    · rw [form,List.getElem?_append_right (Nat.le_of_not_gt h)]
      by_cases inside:i-pre.length < mid.length
      · rw [List.getElem?_append_left inside,List.getElem?_eq_getElem inside]
        have eq:=labelled (List.getElem_mem inside : mid[i-pre.length]∈mid)
        have eqStart:pre.length=start:=rfl
        constructor
        · intro _;exact ⟨by omega,by omega⟩
        · intro _;exact ⟨_,rfl,eq⟩
      · rw [List.getElem?_append_right (Nat.le_of_not_gt inside)]
        constructor
        · rintro ⟨p,hp,eq⟩
          have mem:=belongs (List.mem_of_getElem? hp : p∈post);rw [eq] at mem;exact (right mem).elim
        · rintro ⟨hl,hh⟩;have eqStart:pre.length=start:=rfl;omega
  refine ⟨code,?_,?_⟩
  · have total:start+len ≤ plane.length:=by rw [form];simp [start,pre] at *;omega
    have test (j:ℕ):((plane[j]?).any (fun pt=>decide (pt.2.2=id)))=decide (start ≤ j ∧ j<start+len):=by
      apply Bool.eq_iff_iff.mpr
      simpa only [Option.any_eq_true,decide_eq_true_eq,Set.mem_Ico] using code j
    unfold copyIndices
    simp_rw [test]
    apply List.Pairwise.eq_of_mem_iff (r:=fun a b:ℕ=>a<b)
    · exact List.pairwise_lt_range.filter _
    · apply List.Pairwise.map (R:=fun a b:ℕ=>a<b) <;> try exact List.pairwise_lt_range
      intro a b h;omega
    · intro j
      simp only [List.mem_filter,List.mem_range,decide_eq_true_eq,List.mem_map]
      constructor
      · rintro ⟨_,h,t⟩;exact ⟨j-start,by omega,by omega⟩
      · rintro ⟨i,h,rfl⟩;omega
  · intro S
    ext i
    change (∃p,plane[i]?=some p ∧ p.2.2∈S \ {id}) ↔ (∃p,plane[i]?=some p ∧ p.2.2∈S) ∧ i∉Set.Ico start (start+len)
    rw [←code]
    constructor
    · rintro ⟨p,hp,hs,ne⟩
      refine ⟨⟨p,hp,hs⟩,?_⟩
      rintro ⟨q,hq,eq⟩;rw [hp] at hq;cases hq;exact ne eq
    · rintro ⟨⟨p,hp,hs⟩,no⟩;exact ⟨p,hp,hs,fun eq=>no ⟨p,hp,eq⟩⟩
