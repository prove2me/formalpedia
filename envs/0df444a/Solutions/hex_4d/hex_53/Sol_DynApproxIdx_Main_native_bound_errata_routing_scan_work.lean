-- Prove2me | solution 1 for DynApproxIdx.Main.native_bound_errata_routing_scan_work
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:54:07.430077+00:00
-- url     : https://prove2.me/submissions/8a55708b-6b03-4103-a997-11d21866edd8

import Definitions.hex_c7.hex_2f.Def_DynApproxIdx_Main_NativeErrataRoutingWork
import Theorems.hex_b8.hex_54.Thm_DynApproxIdx_Main_native_errata_routing_tree_shape

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataRoutingWork
open DynApproxIdx.Main.WeightedGroups (Item Tree mass contents build split)
open DynApproxIdx.Main.NativeErrataSubtreeRanks (width)
open DynApproxIdx.Main.NativeErrataRoutingBuild (Job)
open DynApproxIdx.Main.NativeErrataRoutingLog (jobs)
open DynApproxIdx.Main.NativeErrataRoutedWalkStart (ordered root)
open DynApproxIdx.Main.NativeErrataRoutingShape (Shape)
open DynApproxIdx.Main.NativeErrataDepthHandlePass (pivotWidth)
open DynApproxIdx.Main.NativeErrataCatalogWalkRouting (budget)
open DynApproxIdx.Main.NativeErrataRoutingNode (Task)
set_option maxHeartbeats 1500000

private theorem mass_cat (xs ys : List Item) : mass (xs++ys)=mass xs+mass ys := by simp [mass]
private theorem mass_cons (x : Item) (xs : List Item) : mass (x::xs)=x.2+mass xs := by simp [mass]

private theorem splitParts {xs : List Item} {q : ℕ} {a b : List Item} {t : Item} (h : split xs q=(a,some t,b)) :
    xs=a++t::b := by
  induction xs generalizing q a b with
  | nil => simp [split] at h
  | cons u us ih =>
    unfold split at h
    split at h
    · simp only [Prod.mk.injEq,Option.some.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩:=h
      rfl
    · cases e : split us (q-u.2) with
      | mk l zr =>
        cases zr with
        | mk z r =>
          rw [e] at h
          obtain ⟨left,hit,right⟩:=by simpa only [Prod.mk.injEq] using h
          subst a z b
          rw [ih e]
          rfl

private theorem buildCost (fuel : ℕ) (bs : List Item) :
    mass (contents (build fuel bs)) ≤ mass bs ∧ subtreeMass (build fuel bs) ≤ fuel*mass bs := by
  induction fuel generalizing bs with
  | zero => simp [build,contents,mass,subtreeMass]
  | succ fuel ih =>
    cases part : split bs (mass bs/2) with
    | mk a br =>
      cases br with
      | mk val b =>
        cases val with
        | none =>
          simp only [build,part,contents,subtreeMass]
          exact ⟨by simp [mass],Nat.zero_le _⟩
        | some pivot =>
          obtain ⟨la,ha⟩:=ih a
          obtain ⟨lb,hb⟩:=ih b
          have whole : mass bs=mass a+pivot.2+mass b := by rw [splitParts part,mass_cat,mass_cons];omega
          have w : mass (contents (.node (build fuel a) pivot (build fuel b))) ≤ mass bs := by
            simp only [contents,mass_cat,show mass [pivot]=pivot.2 by simp [mass]]
            omega
          refine ⟨by simpa only [build,part] using w,?_⟩
          simp only [build,part,subtreeMass,Nat.succ_mul]
          have disc : mass a+mass b ≤ mass bs := by omega
          have totals := Nat.mul_le_mul_left fuel disc
          rw [Nat.mul_add] at totals
          omega

private theorem widthWord (bs : List Item) (t : Task) : width bs t=mass (NativeErrataRoutingShape.segment bs t) := by
  unfold width NativeErrataRoutingShape.segment
  rw [List.take_add,mass_cat,Nat.add_sub_cancel_left]

private theorem jobsCost (start : ℕ) (bs : List Item) (t : Task) (tr : Tree) (shape : Shape start bs t tr) :
    ((jobs t tr).map (fun j=>width bs j.1)).sum=subtreeMass tr ∧
    ((jobs t tr).map pivotWidth).sum=mass (contents tr) := by
  induction shape with
  | leaf t low zero =>
    simp [jobs,pivotWidth,contents,mass,subtreeMass,width,zero]
  | @fork t l r i fits space atRank left right ihL ihR =>
    have compL := (native_errata_routing_tree_shape.2.1 _ _ _ _ left).2.1
    have compR := (native_errata_routing_tree_shape.2.1 _ _ _ _ right).2.1
    have here := (native_errata_routing_tree_shape.2.1 _ _ _ _ (Shape.fork i fits space atRank left right)).2.1
    have bound : (contents l).length=i-t.low := by
      rw [compL]
      simp only [NativeErrataRoutingShape.segment,List.length_take,List.length_drop,Task.left]
      have := atRank.1
      omega
    have atPivot : t.low+(contents l).length=i := by rw [bound];have := atRank.1;omega
    have widthRoot := (widthWord bs t).trans (congrArg mass here).symm
    simp only [jobs,atPivot,pivotWidth,List.map_cons,List.map_append,List.sum_cons,List.sum_append,ihL.1,ihR.1,ihL.2,ihR.2,
      subtreeMass,widthRoot,contents,mass_cat,show mass [bs[i]]=bs[i].2 by simp [mass]]
    omega

theorem solution : NativeErrataRoutingWork.Spec := by
  refine ⟨buildCost,?_,?_⟩
  · intro g n bs shape log
    obtain ⟨lower,pivots⟩:=jobsCost _ _ _ _ shape
    have total : mass (contents (root g n bs).2)=mass bs := by
      have h := (native_errata_routing_tree_shape.2.1 _ _ _ _ shape).2.1
      simpa [root,NativeErrataRoutingShape.segment,NativeErrataRoutingBuild.rootTask] using congrArg mass h
    exact ⟨lower.trans_le (buildCost (Nat.log 2 (mass bs)+1) bs).2,pivots.trans total⟩
  · intro bs log A B C D
    induction log with
    | nil => simp
    | cons j js ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.mul_add] at ih ⊢
      simp only [budget] at *
      omega
