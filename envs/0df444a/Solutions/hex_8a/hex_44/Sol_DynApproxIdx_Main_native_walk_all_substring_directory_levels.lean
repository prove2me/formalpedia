-- Prove2me | solution 1 for DynApproxIdx.Main.native_walk_all_substring_directory_levels
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:51:04.713528+00:00
-- url     : https://prove2.me/submissions/98a97dd8-0c3e-4ac3-ad2c-46067c6f56f0

import Definitions.hex_0a.hex_db.Def_DynApproxIdx_Main_NativeFringePassLoop
import Theorems.hex_8c.hex_f3.Thm_DynApproxIdx_Main_native_step_substring_directory
open DynApproxIdx.Main RangeTree.RAM SignatureArena NativeOrderedLookup NativeParseInfo NativeNumericFormation
open NativeFringeLayerController NativeFringeDirectoryWalk NativeFringePassLoop NativeSubstringArmExecution
open NativeFragmentSplit NativeFragmentEndpoint SubstringFringeView
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000
private def V (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) := e.small R s.mem ∧ e.eval s.mem=x
private theorem cell' {R ptr off n r : ℕ} (s : NatState) (pr : s.mem r=ptr) (sm:r<64) (lo:128 ≤ ptr) (cap:ptr+off<R)
    (value:s.mem (ptr+off)=n) (fit:n<R) : V R s (cell r off) n := by
  have eq:(cell r off).eval s.mem=n := by simpa [cell,pointer,Expr.eval,Op.nat,pr] using value
  exact ⟨⟨⟨⟨Or.inl sm,pr.trans_lt (by omega)⟩,by change off<R;omega⟩,Or.inr (by change 128 ≤ s.mem r+off;omega),eq.trans_lt fit⟩,eq⟩

private theorem guards {R : ℕ} (C : Context) {p : ℕ} (s : NatState) (h : Cursor C p s)
    (lo : 128 ≤ C.header) (hc : C.header+13<R) (cap : C.stop<R) (pc:p<R) :
    V R s (reg 23) p ∧ V R s (cell 63 11) C.stop := by
  obtain ⟨r23,r63,r11,_⟩:=h
  exact ⟨⟨⟨Or.inl (by decide),r23.trans_lt pc⟩,r23⟩,cell' s r63 (by decide) lo (by omega) r11 cap⟩

private theorem nextView (v : View) (a : NativeFringeDirectory.Row) (j : Layer) (levels : List Level)
    (hv : j.view=v) : endView v ((a,j)::levels)=endView j.next levels := by
  subst v
  rfl

theorem solution : NativeFringePassLoop.Spec := by
  refine ⟨?_,?_⟩
  · intro R C p v w s levels lo hc cap fit
    induction levels generalizing p v w s with
    | nil =>
      obtain ⟨rfl,cur⟩:=fit
      have ⟨guard1,guard2⟩:=guards C s cur.1 lo hc cap cap
      refine ⟨1,s,by decide,Executes.stop ⟨guard1.1,guard2.1⟩ ?_,cur,rfl,rfl,?_,rfl,rfl⟩
      · rw [guard1.2,guard2.2]
      · simp [endView,passes,rows,walk]
    | cons hd tail ih =>
      obtain ⟨a,j⟩:=hd
      obtain ⟨hv,hw,entry,rest⟩:=fit
      have n:=entry.next
      have live : p<C.stop := by omega
      have ⟨guard1,guard2⟩:=guards C s entry.header.1 lo hc cap (live.trans cap)
      obtain ⟨k,u,kt,act,move⟩:=native_step_substring_directory.1 R C p a j s entry
      have keep:=move
      obtain ⟨loaded,z,zCost,words,L,t,l,r,prep,frame,output,headU,ueq,zi,zo⟩:=move
      obtain ⟨_,_,_,_,_,_,_,_,tok,fringe,_,_,_,_,_⟩:=output
      obtain ⟨k',d,kt',tailAct,headD,history,spell,ft,di,doo⟩:=
        ih (p+8) j.next (j.step.apply j.word) u (rest u keep)
      have trans : BEval R program s (1+k+k') d :=
        .more ⟨guard1.1,guard2.1⟩ (by rw [guard1.2,guard2.2];exact live) act tailAct
      have vi : u.input=s.input := by simpa [ueq,NatState.put] using zi
      have vo : u.output=s.output := by simpa [ueq,NatState.put] using zo
      rw [nextView v a j tail hv]
      refine ⟨1+k+k',d,?_,trans,headD,⟨u,keep,history⟩,?_,?_,di.trans vi,doo.trans vo⟩
      · have sum : elapsed ((a,j)::tail)=1+Charge j+elapsed tail := by
          simp only [elapsed,List.map_cons,List.sum_cons];omega
        rw [sum];omega
      · change (endView j.next tail).tokens ((passes tail).foldl (fun x step=>step.apply x) (j.step.apply w))=
          (passes tail).foldl (fun x step=>step.apply x) (j.step.apply (v.tokens w))
        rw [←hw,←hv,←tok];exact spell
      · rw [hv] at fringe
        simp only [List.length_cons];omega
  · refine ⟨?_,native_step_substring_directory.2⟩
    dsimp [cell,pointer,Expr.need];repeat' apply And.intro;all_goals decide
