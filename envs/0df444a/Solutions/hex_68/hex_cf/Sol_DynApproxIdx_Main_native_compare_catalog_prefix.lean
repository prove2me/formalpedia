-- Prove2me | solution 1 for DynApproxIdx.Main.native_compare_catalog_prefix
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:39:52.253268+00:00
-- url     : https://prove2.me/submissions/4cbe80c6-ebea-4785-8e28-f64dd02262f0

import Definitions.hex_83.hex_e7.Def_DynApproxIdx_Main_NativeLexPrefixOrder
import Theorems.hex_b2.hex_c2.Thm_DynApproxIdx_Main_native_compare_static_catalog_keys
open DynApproxIdx.Main DynApproxIdx.Main.NativeLexPrefixOrder DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.ErrataDivergence (lcp)
open DynApproxIdx.Main.NativeRopePrefix (value slot saved)
open DynApproxIdx.Main.NativeLexCatalogOrder (writes)
open DynApproxIdx.Main.TerminalPrefixSearch (keyCmp)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem eqCut (a b : List ℕ) (n : ℕ) (fit : n ≤ a.length) :
    keyCmp (a.take n) b=(if n ≤ lcp a b then .eq else keyCmp a b) := by
  induction n generalizing a b with
  | zero => simp [keyCmp,GreedyPrefix.strip]
  | succ n ih =>
    cases a with
    | nil => simp at fit
    | cons x a =>
      cases b with
      | nil => simp [keyCmp,GreedyPrefix.strip,lcp]
      | cons y b =>
        by_cases eq:x=y
        · subst y
          have out := ih a b (by simpa using fit)
          simpa [List.take_succ_cons,keyCmp,GreedyPrefix.strip,lcp,show n < 1+lcp a b ↔ n ≤ lcp a b by omega] using out
        · simp [List.take_succ_cons,keyCmp,GreedyPrefix.strip,lcp,eq]

private theorem equalImplies (a b : List ℕ) (test : keyCmp a b=.eq) : lcp a b=a.length := by
  induction a generalizing b with
  | nil => simp [lcp]
  | cons x a ih =>
    cases b with
    | nil => simp [keyCmp,GreedyPrefix.strip] at test
    | cons y b =>
      by_cases eq:x=y
      · subst y
        have h := ih b (by simpa [keyCmp,GreedyPrefix.strip] using test)
        simp [lcp,h,Nat.add_comm]
      · simp [keyCmp,GreedyPrefix.strip,eq] at test
        have same : y=x := test
        exact False.elim (eq same.symm)

private theorem pure (strict : Bool) (a b : List ℕ) (n : ℕ) (fit : n ≤ a.length) :
    prefixBit strict a b n=NativeAnchorKeyCompare.testKey strict (a.take n) b := by
  have cmp := native_compare_static_catalog_keys.2.2.1 a b
  have lexical : decide (a ≤ b)=NativeAnchorKeyCompare.testKey false a b := by
    cases t:NativeAnchorKeyCompare.testKey false a b
    · have h : ¬ a ≤ b := fun le=>by have := cmp.mpr le; simp [t] at this
      simp [h]
    · simp [cmp.mp t]
  unfold prefixBit
  by_cases trimmed : n ≤ lcp a b
  · simp [trimmed,NativeAnchorKeyCompare.testKey,eqCut a b n fit]
  · have ne : keyCmp a b≠.eq := fun h=>trimmed (by rw [equalImplies a b h];exact fit)
    rw [if_neg trimmed,lexical]
    unfold NativeAnchorKeyCompare.testKey
    rw [eqCut a b n fit,if_neg trimmed]
    cases h:keyCmp a b <;> simp [h] at ne ⊢

private theorem lcpBound (a b : List ℕ) : lcp a b ≤ a.length := by
  induction a generalizing b with
  | nil => simp [lcp]
  | cons x a ih =>
    cases b with
    | nil => simp [lcp]
    | cons y b =>
      by_cases eq:x=y
      · have tail := ih b
        simp [lcp,eq]
        omega
      · simp [lcp,eq]

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem stored {R g : ℕ} (s : NatState) (r v : ℕ) (r6 : s.mem 6=g) (rlo : 128 ≤ g)
    (room : g+r<R) (hit : s.mem (g+r)=v) (fit : v<R) :
    val R s (value r) v := by
  have addr : (slot r).eval s.mem=g+r := by change s.mem 6+r=g+r;rw [r6]
  refine ⟨?_,?_,?_,?_⟩
  · change s.mem ((slot r).eval s.mem)=v
    rw [addr,hit]
  · exact ⟨⟨Or.inl (by decide),r6 ▸ (by omega)⟩,by change r<R;omega⟩
  · rw [addr]
    exact Or.inr (by omega)
  · rw [addr,hit]
    exact fit

private theorem conclude {R n c reply : ℕ} (u : NatState)
    (test : val R u (reg 23) c) (limit : val R u (value 14) n) (mark : val R u (value 15) reply) :
    ∃ (cost : ℕ) (d : NatState),cost ≤ 2 ∧ BEval R finish u cost d ∧
      d.mem 22=(if n ≤ c then reply else u.mem 22) ∧ d.input=u.input ∧ d.output=u.output ∧
      ∀j,j≠22 → d.mem j=u.mem j := by
  by_cases live : c < n
  · exact ⟨1,u,by decide,.yes ⟨test.2,limit.2⟩ (by rw [test.1,limit.1];exact live) (.skip _),
      by rw [if_neg (by omega)],rfl,rfl,fun _ _=>rfl⟩
  · let d:=u.put 22 reply
    have put : BEval R (.set 22 (value 15)) u 1 d := by
      change BEval R _ u 1 (u.put 22 reply)
      rw [←mark.1]
      exact .set mark.2
    exact ⟨2,d,le_rfl,.no ⟨test.2,limit.2⟩ (by rw [test.1,limit.1];omega) put,
      by simp [d,NatState.put,if_pos (by omega : n ≤ c)],rfl,rfl,fun j ex=>Function.update_of_ne ex _ _⟩

theorem solution : NativeLexPrefixOrder.Spec := by
  refine ⟨pure,?_,?_⟩
  · intro back strict σ g h q l r bound depth n name inv x y s data set room h14 h15 nfit nword svar
    obtain ⟨i,u,ib,exec,order,common,ip,ot,keep⟩:=native_compare_static_catalog_keys.2.2.2.1 back σ g h q l r bound depth name inv x y s data set
    have low:=data.1.1
    have hLow : 128 ≤ h := by have := set.low;have := set.header;omega
    have gSaved : saved g h q 6 :=
      ⟨by decide,by decide,Or.inl (by omega),Or.inl (by omega),Or.inl (by have := set.low;omega)⟩
    have word6 : u.mem 6=g := (keep 6 gSaved (by simp [writes];omega)).trans data.2.1
    have word14 : u.mem (g+14)=n := (keep _ h14 (by simp [writes])).trans nword
    have word15 : u.mem (g+15)=(if strict then 0 else 1) := (keep _ h15 (by simp [writes])).trans svar
    have textFit : (x.text back).length < cap σ := by
      obtain ⟨_,_,_,_,_,_,_,_,bound,_⟩:=data
      exact bound _ (by simp [NativeLexCatalogOrder.Key.words])
    have fit : ErrataDivergence.lcp (x.text back) (y.text back) < cap σ := (lcpBound ..).trans_lt textFit
    have test : val (cap σ) u (reg 23) (lcp (x.text back) (y.text back)) := ⟨common,Or.inl (by decide),common ▸ fit⟩
    have nxt := stored (R:=cap σ) u 14 n word6 low (by omega) word14 (by omega)
    have modeFit : (if strict then 0 else 1) < cap σ := by split <;>omega
    have mode := stored (R:=cap σ) u 15 _ word6 low (by omega) word15 modeFit
    obtain ⟨j,d,jb,after,bit,di,dout,frame⟩:=conclude u test nxt mode
    refine ⟨i+j,d,by omega,.seq exec after,?_,(frame 23 (by decide)).trans common,
      di.trans ip,dout.trans ot,fun z ne save nw=>(frame z ne).trans (keep z save nw)⟩
    rw [←pure strict _ _ n nfit,bit,order,prefixBit]
    by_cases agree : n ≤ lcp (x.text back) (y.text back) <;> cases strict <;> simp [agree]
  · intro back
    refine ⟨native_compare_static_catalog_keys.2.2.2.2 back,?_⟩
    dsimp [finish,value,slot,Cmd.room,Expr.need]
    decide
