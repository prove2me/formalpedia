-- Prove2me | solution 1 for DynApproxIdx.Main.native_errata_routing_preorder_addresses
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:39:59.151661+00:00
-- url     : https://prove2.me/submissions/b161d5cc-8a24-4309-a7f4-26e1ad24f5a2

import Definitions.hex_84.hex_4e.Def_DynApproxIdx_Main_NativeErrataJobOrder
import Theorems.hex_b8.hex_54.Thm_DynApproxIdx_Main_native_errata_routing_tree_shape

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataJobOrder
open DynApproxIdx.Main.NativeErrataRoutingShape (Shape)
open DynApproxIdx.Main.NativeErrataRoutingLog (jobs)
open DynApproxIdx.Main.NativeErrataRoutingNode (Task)
open DynApproxIdx.Main.NativeErrataRoutingBuild (Job)
open DynApproxIdx.Main.WeightedGroups (Item Tree)
set_option maxHeartbeats 1500000

private theorem leftMass {start : ℕ} {bs : List Item} {t : Task} {l : Tree}
    (good : Shape start bs t l) : (WeightedGroups.contents l).length=t.count := by
  obtain ⟨len,eq,_,_⟩:=native_errata_routing_tree_shape.2.1 start bs t l good
  rw [eq]
  unfold NativeErrataRoutingShape.segment
  rw [List.length_take,List.length_drop]
  omega

private theorem order {start : ℕ} {bs : List Item} {t : Task} {tree : Tree}
    (shape : Shape start bs t tree) :
    (jobs t tree).Pairwise (fun a b=>center a < center b) ∧
    ∀ j∈jobs t tree,t.node ≤ j.1.node ∧ j.1.endAt ≤ t.endAt := by
  induction shape with
  | leaf t _ _ =>
    rw [jobs]
    refine ⟨by simp,?_⟩
    intro j h
    rcases List.mem_singleton.mp h with rfl
    exact ⟨le_rfl,le_rfl⟩
  | @fork t l r i hi bound pivot left right il ir =>
    have rank : t.low+(WeightedGroups.contents l).length=i := by
      rw [leftMass left]
      change t.low+(i-t.low)=i
      have := pivot.1
      omega
    rw [jobs,rank]
    have limits := native_errata_routing_tree_shape.2.2.2 start bs t i hi l r pivot left right
    have meet:=limits.2.1
    have endEq:=limits.2.2
    have lStart : (t.left i).node=t.node+4 := rfl
    have lSpan : (t.left i).endAt=(t.left i).node+8*(t.left i).count+4 := rfl
    refine ⟨List.pairwise_cons.mpr ⟨?_,List.pairwise_append.mpr ⟨il.1,ir.1,?_⟩⟩,?_⟩
    · intro a ha
      change t.node < a.1.node
      rcases List.mem_append.mp ha with first | second
      · have al := (il.2 a first).1
        omega
      · have ar := (ir.2 a second).1
        omega
    · intro a ha b hb
      change a.1.node < b.1.node
      have aEnd := (il.2 a ha).2
      have bStart := (ir.2 b hb).1
      have asz : a.1.endAt=a.1.node+8*a.1.count+4 := rfl
      omega
    · intro a h
      rcases List.mem_cons.mp h with rfl | inTail
      · exact ⟨le_rfl,le_rfl⟩
      rcases List.mem_append.mp inTail with al | ar
      · obtain ⟨lo,upper⟩:=il.2 a al
        have rSpan : (t.right i).endAt=(t.right i).node+8*(t.right i).count+4 := rfl
        omega
      · obtain ⟨lo,upper⟩:=ir.2 a ar
        omega

private theorem sameOrder {us vs : List Job} (perm : us.Perm vs)
    (usOrder : us.Pairwise (fun a b=>center a ≤ center b))
    (vsOrder : vs.Pairwise (fun a b=>center a < center b)) : us=vs := by
  induction vs generalizing us with
  | nil => exact List.perm_nil.mp perm
  | cons v vs ih =>
    cases us with
    | nil =>
      have absurd := perm.length_eq
      simp at absurd
    | cons u us =>
      have uMem : u ∈ v::vs := perm.mem_iff.mp (List.mem_cons_self ..)
      have vMem : v ∈ u::us := perm.mem_iff.mpr (List.mem_cons_self ..)
      obtain ⟨vFirst,vRest⟩:=List.pairwise_cons.mp vsOrder
      obtain ⟨uFirst,uRest⟩:=List.pairwise_cons.mp usOrder
      have eq : u=v := by
        by_contra same
        have after : u∈vs := (List.mem_cons.mp uMem).resolve_left same
        have other : v∈us := (List.mem_cons.mp vMem).resolve_left (Ne.symm same)
        exact (not_lt_of_ge (uFirst v other)) (vFirst u after)
      subst u
      rw [ih (List.Perm.cons_inv perm) uRest vRest]

private theorem dense {start : ℕ} {bs : List Item} {t : Task} {tree : Tree}
    (shape : Shape start bs t tree) :
    (jobs t tree).map center=List.range' t.node (2*t.count+1) 4 := by
  induction shape with
  | leaf t _ zero => rw [jobs,zero];rfl
  | @fork t l r i hi bound pivot left right il ir =>
    have rank : t.low+(WeightedGroups.contents l).length=i := by
      rw [leftMass left]
      change t.low+(i-t.low)=i
      have := pivot.1
      omega
    rw [jobs,rank,List.map_cons,List.map_append,il,ir]
    have leftStart : (t.left i).node=t.node+4 := rfl
    have rightStart : (t.right i).node=(t.node+4)+4*(2*(t.left i).count+1) := by
      change t.node+4+8*(i-t.low)+4=t.node+4+4*(2*(i-t.low)+1)
      omega
    have width : (2*(t.left i).count+1)+(2*(t.right i).count+1)=2*t.count := by
      have lo:=pivot.1
      have hi:=pivot.2.1
      change (2*(i-t.low)+1)+(2*(t.low+t.count-(i+1))+1)=2*t.count
      omega
    rw [leftStart,rightStart,List.range'_append,width]
    rfl

theorem solution : NativeErrataJobOrder.Spec := by
  exact ⟨fun _ _ _ _ h=>order h,fun _ _ _ _ h=>dense h,fun _ _ _ _ _ h perm sorted=>sameOrder perm sorted (order h).1⟩
