-- Prove2me | solution 1 for DynApproxIdx.Main.native_load_errata_subtree_pivot_bucket
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:37:46.691707+00:00
-- url     : https://prove2.me/submissions/81be8209-9b7b-49ce-a093-0a53d6009b8c

import Definitions.hex_f1.hex_a0.Def_DynApproxIdx_Main_NativeErrataSubtreePivot
import Theorems.hex_b8.hex_54.Thm_DynApproxIdx_Main_native_errata_routing_tree_shape

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataSubtreePivot DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeErrataRoutingNode (Task)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩
private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2

private theorem addVal {R s e f a b} (u : val R s e a) (v : val R s f b) : val R s (e+f) (a+b) := by
  refine ⟨?_,u.2,v.2⟩
  change e.eval s.mem+f.eval s.mem=_
  rw [u.1,v.1]

private theorem loadVal {R s e p x} (address : val R s e p) (lo : 128 ≤ p) (word : s.mem p=x) (fit : x < R) :
    val R s (Expr.load e) x := by
  refine ⟨(congrArg s.mem address.1).trans word,address.2,?_,?_⟩
  · rw [address.1]
    exact Or.inr lo
  · rw [address.1,word]
    exact fit

private theorem literal {R k : ℕ} (s : NatState) (p : k < R) : val R s (Expr.lit k) k := ⟨rfl,p⟩


theorem solution : NativeErrataSubtreePivot.Spec := by
  constructor
  · intro R start bs t tree s shape pos lo hi r10 r12 lowFit cells
    cases shape with
    | leaf t _ zero => omega
    | @fork t left right i bounds bounded pivot shLeft shRight =>
      have split:=native_errata_routing_tree_shape.2.2.2 start bs t i bounds left right pivot shLeft shRight
      have rightLo : (t.right i).node < R := by
        have same : (t.right i).node+8*(t.right i).count+4=t.endAt := split.2.2
        omega
      have store : s.mem (t.node+3)=(t.right i).node := by
        rw [split.1] at cells
        have fit : 3 < (t.header i bs[i].1++NativeErrataRouting.image (t.left i).node left++
            NativeErrataRouting.image (t.right i).node right).length := by simp [Task.header]
        have value:=cells 3 fit
        exact value
      have Rbig : 8 < R := by have span : t.endAt=t.node+8*t.count+4 := rfl;omega
      have rowFit : t.node < R := by have span : t.endAt=t.node+8*t.count+4 := rfl;omega
      have root:=regVal (R:=R) s 12 t.node (by decide) r12 rowFit
      have rightAddr:=addVal root (literal s (by omega : 3 < R))
      have rightWord:=loadVal rightAddr (by omega) store rightLo
      have leanRight : (t.right i).node=t.node+8+8*(i-t.low) := by
        change t.node+4+8*(i-t.low)+4=_
        omega
      have guess : val R s ((Expr.load (reg 12+3)-(reg 12+8))/8) (i-t.low) := by
        refine ⟨?_,⟨rightWord.2,(addVal root (literal s Rbig)).2⟩,Rbig⟩
        change ((Expr.load (reg 12+3)).eval s.mem-(reg 12+8).eval s.mem)/8=i-t.low
        have base : (reg 12+8).eval s.mem=t.node+8 := (addVal root (literal s Rbig)).1
        have read : (Expr.load (reg 12+3)).eval s.mem=(t.right i).node := rightWord.1
        rw [read,base,leanRight,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide)]
      have sum : val R s (reg 10+(Expr.load (reg 12+3)-(reg 12+8))/8) i := by
        have total := addVal (regVal s 10 t.low (by decide) r10 lowFit) guess
        have same : t.low+(i-t.low)=i := Nat.add_sub_of_le pivot.1
        rwa [same] at total
      let d:=s.put 41 i
      exact ⟨i,d,bounds,pivot,by simp [d,NatState.put],putValue sum,rfl,rfl,
        fun j no=>by simp [d,NatState.put,Function.update_of_ne no]⟩
  · dsimp [program,Cmd.room,Expr.need]
    decide
