-- Prove2me | solution 1 for DynApproxIdx.Main.native_enter_rejected_fixed_scale_mode
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T23:02:58.25065+00:00
-- url     : https://prove2.me/submissions/448d10b5-162c-4dfd-814a-eeaeee39c01d

import Definitions.hex_d5.hex_c7.Def_DynApproxIdx_Main_NativeEnterRejectedMode
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame

open DynApproxIdx.Main DynApproxIdx.Main.NativeEnterRejectedMode DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.FixedScaleController (header directory setAll)
open DynApproxIdx.Main.NativeFallbackEditFrame (base)
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell)
set_option maxHeartbeats 1500000

private abbrev Assignment := ℕ×Expr×ℕ
private def evaluate (seq : List Assignment) (s : NatState) : NatState :=
  seq.foldl (fun u x=>u.put x.1 x.2.2) s
private def verified (R : ℕ) : List Assignment→NatState→Prop
  | [],_ => True
  | (r,e,v)::xs,s => e.eval s.mem=v ∧ e.small R s.mem ∧ verified R xs (s.put r v)
private theorem exec {R} (xs : List Assignment) (s : NatState) (ok : verified R xs s) :
    BEval R (setAll (xs.map (fun x=>(x.1,x.2.1)))) s xs.length (evaluate xs s) := by
  induction xs generalizing s with
  | nil => exact .skip _
  | cons x xs ih =>
    obtain ⟨eq,small,tail⟩:=ok
    have fst : BEval R (.set x.1 x.2.1) s 1 (s.put x.1 x.2.2) := by rw [←eq];exact .set small
    change BEval R (.seq (.set x.1 x.2.1) (setAll (xs.map (fun x=>(x.1,x.2.1))))) s (xs.length+1) (evaluate xs (s.put x.1 x.2.2))
    rw [Nat.add_comm]
    exact .seq fst (ih _ tail)
private theorem preserveOther {j} (xs : List Assignment) (s : NatState) (no : j∉xs.map Prod.fst) :
    (evaluate xs s).mem j=s.mem j := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have h : j≠x.1 ∧ j∉xs.map Prod.fst := by simpa only [List.map_cons,List.mem_cons,not_or] using no
    change (evaluate xs (s.put x.1 x.2.2)).mem j=s.mem j
    rw [ih _ h.2]
    simp [NatState.put,Function.update_of_ne h.1]

def assignments (U inv live : ℕ) : List Assignment :=
  [(63,.lit base,base),(42,arena,U),(43,reg 48+reg 42,pattern U inv),(44,reg 48+2*reg 42,snapshot U inv),
    (45,reg 48+3*reg 42,scratch U inv),(46,root,live),(47,68*reg 42,width U),
    (58,69*reg 42+8,middle U),(59,69*reg 42+16,descriptor U)]

theorem solution : NativeEnterRejectedMode.Spec := by
  constructor
  · intro R U inv live s ready
    obtain ⟨arenaWord,invWord,rootWord,flag,large,⟨split,capacity⟩,rootFit⟩:=ready
    have invFit : inv<R := by unfold scratch at capacity;omega
    have UFit : U<R := by unfold scratch at capacity;omega
    have enough : 160<R := by omega
    let es:=assignments U inv live
    let u:=evaluate es s
    have readyPlan : verified R es s := by
      have allHigh : 128 ≤ header+7 ∧ 128 ≤ directory := by decide
      have aFit : header+7<R := by change 135<R;omega
      have dFit : directory<R := by change 160<R;omega
      have small : ∀ x∈([base,2,3,68,69,8,16] : List ℕ),x<R := by
        intro x h
        simp [base] at h
        omega
      change s.mem 135=U at arenaWord
      change s.mem 160=live at rootWord
      simp only [es,assignments,verified,arena,root,Expr.eval,Expr.small,Expr.reg,Op.nat,
        NatState.put,Function.update_of_ne,arenaWord,invWord,rootWord,
        pattern,snapshot,scratch,width,middle,descriptor,show header+7=135 from rfl,show directory=160 from rfl] 
      norm_num [Outside,Op.nat,header,directory,base] at *
      omega
    have run : BEval R (setAll slots) s 9 u := exec es s readyPlan
    have reg63 : u.mem 63=base := by simp [u,evaluate,es,assignments,NatState.put,Function.update_of_ne]
    have stored : registers.map u.mem=config U inv live := by
      simp [registers,u,evaluate,es,assignments,NatState.put,Function.update_of_ne,invWord,config]
    have regsFit : ∀r∈registers,r<63 := by
      intro r h
      simp [registers] at h
      omega
    have valuesFit : ∀v∈config U inv live,v<R := by
      intro v h
      simp [config] at h
      unfold pattern snapshot scratch width middle descriptor at *
      omega
    have regFit (r : ℕ) (h : r∈registers) : r < 63 ∧ u.mem r<R := by
      have item : u.mem r∈config U inv live := stored ▸ List.mem_map.mpr ⟨r,h,rfl⟩
      exact ⟨regsFit r h,valuesFit _ item⟩
    obtain ⟨d,writes,values,_,di,doo,frame⟩:=native_save_and_restore_errata_call_frame.1
      R base 0 registers u (by decide) (by change 149<R;omega) reg63 regFit
    have preserved (j : ℕ) (floor : 128 ≤ j) (apart : j<base ∨ base+8≤j) : d.mem j=s.mem j :=
      (frame _ (by change j<base ∨ base+8≤j;exact apart)).trans
        (preserveOther es s (by simp [es,assignments];omega))
    refine ⟨d,.seq run writes,?_,(preserved _ (by decide) (Or.inl (by decide))).trans flag,di,doo,preserved⟩
    simpa only [Nat.add_zero,stored] using values
  · refine ⟨?_,(native_save_and_restore_errata_call_frame.2.2 0 registers (by
      intro r h
      simp [registers] at h
      omega)).1⟩
    dsimp [slots,setAll,arena,root,Cmd.room,Expr.need]
    decide
