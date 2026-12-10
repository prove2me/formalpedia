-- Prove2me | solution 1 for DynApproxIdx.Main.native_execute_compact_majority_step
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:45:48.934037+00:00
-- url     : https://prove2.me/submissions/06c54d88-8f17-433a-a0be-d30ade10e08c

import Definitions.hex_bc.hex_bf.Def_DynApproxIdx_Main_NativeCompactMajorityStep
import Theorems.hex_1d.hex_b6.Thm_DynApproxIdx_Main_native_load_compact_majority_endpoints
import Theorems.hex_22.hex_37.Thm_DynApproxIdx_Main_native_search_both_catalog_prefix_bounds
import Theorems.hex_89.hex_59.Thm_DynApproxIdx_Main_native_commit_compact_majority_child
import Theorems.hex_a0.hex_62.Thm_DynApproxIdx_Main_absolute_compact_majority_window

open DynApproxIdx.Main DynApproxIdx.Main.NativeCompactMajorityStep DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeRopePrefix (value put slot)
open DynApproxIdx.Main.NativeLexCatalogOrder (Key)
open DynApproxIdx.Main.CompactMajorityReference (Window amount)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem stored {R g : ℕ} (s : NatState) (r v : ℕ) (r6 : s.mem 6=g) (rlo : 128 ≤ g)
    (room : g+r < R) (hit : s.mem (g+r)=v) (fit : v < R) :
    val R s (value r) v := by
  have addr : (slot r).eval s.mem=g+r := by change s.mem 6+r=g+r;rw [r6]
  refine ⟨?_,?_,?_,?_⟩
  · change s.mem ((slot r).eval s.mem)=v
    rw [addr,hit]
  · exact ⟨⟨Or.inl (by decide),r6 ▸ (by omega)⟩,by change r < R;omega⟩
  · rw [addr]
    exact Or.inr (by omega)
  · rw [addr,hit]
    exact fit

private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩

private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2


private theorem storeValue {R g} (s : NatState) (j : ℕ) (e : Expr) (x : ℕ) (high : 128 ≤ g) (fit : g+j < R)
    (r6 : s.mem 6=g) (ok : val R s e x) :
    BEval R (put j e) s 1 (s.put (g+j) x) := by
  have loc : (slot j).eval s.mem=g+j := by change s.mem 6+j=g+j;rw [r6]
  have small : (slot j).small R s.mem := ⟨(regVal s 6 g (by decide) r6 (by omega)).2,by change j < R;omega⟩
  have ext : Outside 64 ((slot j).eval s.mem) := by rw [loc];exact Or.inr (by omega)
  change BEval R (.store (slot j) e) s 1 (s.put (g+j) x)
  rw [←loc,←ok.1]
  exact .store small ext ok.2

private theorem lcpBound (a b : List ℕ) : ErrataDivergence.lcp a b ≤ a.length := by
  induction a generalizing b with
  | nil => simp [ErrataDivergence.lcp]
  | cons x a ih =>
    cases b with
    | nil => simp [ErrataDivergence.lcp]
    | cons y b =>
      by_cases eq:x=y
      · have tail := ih b
        simp [ErrataDivergence.lcp,eq]
        omega
      · simp [ErrataDivergence.lcp,eq]


private theorem lengthRead {R g l desc m : ℕ} (s : NatState) (glo : 128 ≤ g) (room : g+30 < R)
    (base : s.mem 6=g) (idx : s.mem (g+16)=l) (lLo : 128 ≤ l) (lFit : l < R)
    (descLo : 128 ≤ desc) (descFit : desc+3 < R) (pointer : s.mem l=desc) (hit : s.mem (desc+2)=m) (mf : m < R) :
    val R s medianLength m := by
  have row := stored (R:=R) s 16 l base glo (by omega) idx lFit
  have ref : val R s (.load (value 16)) desc :=
    ⟨by change s.mem ((value 16).eval s.mem)=desc;rw [row.1,pointer],
      row.2,by rw [row.1];exact Or.inr lLo,by rw [row.1,pointer];omega⟩
  have a : (Expr.load (value 16)+2:Expr).eval s.mem=desc+2 := by change (Expr.load (value 16)).eval s.mem+2=desc+2;rw [ref.1]
  refine ⟨?_,⟨ref.2,by change 2 < R;omega⟩,?_,?_⟩
  · change s.mem ((Expr.load (value 16)+2:Expr).eval s.mem)=m
    rw [a,hit]
  · rw [a]
    exact Or.inr (by omega)
  · rw [a,hit]
    exact mf

private theorem rawAt (back : Bool) (ys : List Key) (i : ℕ) :
    AbsoluteMajorityWindow.raw (rawKeys back ys) i=(((ys[i]?).map (Key.text back)).getD []) := by
  simp [AbsoluteMajorityWindow.raw,rawKeys,List.getElem?_map]

private theorem seekBound (fuel lo width : ℕ) (test : ℕ→Bool) :
    (TerminalPrefixSearch.seek fuel lo width test).1 ≤ lo+width := by
  induction fuel generalizing lo width with
  | zero => simp [TerminalPrefixSearch.seek]
  | succ f ih =>
    cases width with
    | zero => simp [TerminalPrefixSearch.seek]
    | succ w =>
      let half:=(w+1)/2
      have smaller : half ≤ w := by dsimp [half];omega
      unfold TerminalPrefixSearch.seek
      dsimp only
      split
      · have result := ih lo half
        simpa [half] using result.trans (show lo+half ≤ lo+(w+1) by omega)
      · have result := ih (lo+half+1) (w-half)
        have eq : lo+half+1+(w-half)=lo+(w+1) := by omega
        simpa [half,eq] using result.trans (show lo+half+1+(w-half)≤lo+(w+1) by omega)

private theorem sameBand (back strict : Bool) (ys : List Key) (v : Window) (m : Key) (n : ℕ) :
    NativeLexPrefixBands.selection back strict m ys n v.lo v.hi =
    AbsoluteMajorityWindow.search (rawKeys back ys) v strict ((m.text back).take n) := by
  have eq : NativeLexPrefixBisect.test back strict m ys n =
      AbsoluteMajorityWindow.prefixTest (rawKeys back ys) strict ((m.text back).take n) := by
    funext j
    simp [NativeLexPrefixBisect.test,AbsoluteMajorityWindow.prefixTest,rawAt,NativeAnchorKeyCompare.testKey] <;> rfl
  simp [NativeLexPrefixBands.selection,AbsoluteMajorityWindow.search,amount,eq]

theorem solution : NativeCompactMajorityStep.Spec := by
  constructor
  · intro back σ g h q table pieces depth allowance name inv x y m ys v I s input keys step
    let d:=AbsoluteMajorityWindow.common keys v
    let mid:=AbsoluteMajorityWindow.median v
    have ep:=input.endpoints
    have low:=ep.low
    have room:=ep.room
    have top:=ep.tableFit
    have live:=ep.positive
    let R:=cap σ
    have dge : v.offset ≤ d := (absolute_compact_majority_window.1 keys v input.valid).1
    have rule:=absolute_compact_majority_window.2 keys v input.ordered input.valid
    have good (w : Window) (hp : step.next=some w) : AbsoluteMajorityWindow.Valid keys w ∧ amount w < amount v :=
      rule.2 w (by rw [rule.1];exact hp)
    obtain ⟨i,u,ib,endpoints,lcp,midRef,tableRef,ip,ot,preserve⟩:=native_load_compact_majority_endpoints.1
      back σ g h q table pieces depth name inv x y v s ep
    have common : u.mem (g+26)=d := by rw [lcp,input.first,input.last];rfl
    have keep (j : ℕ) (member : j∈([6,g+20,g+21,g+22,g+28,table+mid,m.descriptor+2]:List ℕ)) :
        u.mem j=s.mem j := preserve j (input.keepState j member)
    obtain ⟨base,atLo,atHi,atOffset,flag⟩:=input.running
    have start : State g v true u :=
      ⟨(keep _ (by simp)).trans base,(keep _ (by simp)).trans atLo,(keep _ (by simp)).trans atHi,
        (keep _ (by simp)).trans atOffset,(keep _ (by simp)).trans flag⟩
    have gU : u.mem 6=g := start.1
    have ref : u.mem (table+mid)=m.descriptor := (keep _ (by simp)).trans input.medianRef
    have size : u.mem (m.descriptor+2)=(m.text back).length := (keep _ (by simp)).trans input.medianSize
    have inputR : (x.text back).length < R := by
      obtain ⟨_,_,_,_,_,_,_,_,fit,_⟩:=ep.keys
      exact fit _ (by simp [Key.words])
    have dfit : d < R := by rw [←common,lcp];exact (lcpBound ..).trans_lt inputR
    have middleHi : mid < v.hi := by unfold mid AbsoluteMajorityWindow.median amount;omega
    have middleLo : v.lo ≤ mid := Nat.le_add_right .. 
    have midLo : 128 ≤ table+mid := by
      have l : 128 ≤ table+v.lo := ep.keys.1.2.2.1
      omega
    have med : val R u medianLength (m.text back).length := lengthRead u low room gU midRef midLo (by omega)
      input.descriptor.1 input.descriptor.2 ref size input.medianFit
    have absValue : val R u (value 26) d := stored (R:=R) u 26 d gU low (by omega) common dfit
    have medEq : AbsoluteMajorityWindow.raw keys mid=m.text back := by rw [rawAt,input.mid];rfl
    by_cases active : d < (m.text back).length
    · have nfit : d+1 < R := (Nat.succ_le_of_lt active).trans_lt input.medianFit
      let v₀:=u.put (g+14) (d+1)
      have th : val R u (value 26+1) (d+1) := by
        refine ⟨?_,absValue.2,by change 1 < R;omega⟩
        change (value 26).eval u.mem+1=d+1
        rw [absValue.1]
      have next : BEval R threshold u 1 v₀ := storeValue u 14 _ _ low (by omega) gU th
      have layout := input.bands u start active common midRef tableRef preserve
      let a:=NativeLexPrefixBands.selection back false m ys (d+1) v.lo v.hi
      let b:=NativeLexPrefixBands.selection back true m ys (d+1) v.lo v.hi
      obtain ⟨k,w,kb,bands,iw,lower,upper,vi,vo,bandFrame⟩:=native_search_both_catalog_prefix_bounds.1
        back σ g h q (table+mid) table pieces depth (d+1) allowance v.lo v.hi name inv m ys I v₀ layout
      have alo : a.1 < R := layout.lowerSize
      have bhi : b.1 < R := lt_of_le_of_lt (by
        unfold b NativeLexPrefixBands.selection
        have h := seekBound (Nat.clog 2 (v.hi-v.lo+1)) v.lo (v.hi-v.lo) (NativeLexPrefixBisect.test back true m ys (d+1))
        omega) (by omega)
      obtain ⟨out,answer⟩:=input.retained w iw
      obtain ⟨h,t,hb,pick,runSt,ti,to_,pickFrame⟩:=native_commit_compact_majority_child.2.1
        R g d a.1 b.1 v w low room nfit (by omega) alo bhi live.le out answer lower upper
      have chooseN : step =
          ⟨d-v.offset,(if amount v < 2*(b.1-a.1) then some ⟨a.1,b.1,d+1⟩ else none),a.2.length+b.2.length⟩ := by
        dsimp only [step]
        rw [←rule.1]
        unfold AbsoluteMajorityWindow.branch
        change (if d < (AbsoluteMajorityWindow.raw keys mid).length then _ else _) = _
        rw [medEq,if_pos active]
        dsimp only
        rw [←sameBand back false ys v m (d+1),←sameBand back true ys v m (d+1)]
      have actual : BEval R (march back) u (1+(1+(k+h))) t :=
        .yes ⟨absValue.2,med.2⟩ (by rw [absValue.1,med.1];exact active) (.seq next (.seq bands pick))
      refine ⟨i+(1+(1+(k+h))),t,?_,.seq endpoints actual,?_,ti.trans (vi.trans ip),to_.trans (vo.trans ot),?_,good⟩
      · change k ≤ 9+(allowance+6)*(a.2.length+b.2.length) at kb
        rw [chooseN]
        change i+(1+(1+(k+h))) ≤ 41+(pieces+4)*(x.slices.length+y.slices.length)+(allowance+6)*(a.2.length+b.2.length)
        omega
      · have relay : v.offset+(d-v.offset)=d := by omega
        rw [chooseN]
        by_cases chooseChild : amount v < 2*(b.1-a.1) <;> simpa [NativeCompactMajorityStep.State,result,chooseChild,relay] using runSt
      · intro p hp
        exact (pickFrame p hp.2.2.2).trans ((bandFrame p hp.2.2.1).trans
          ((Function.update_of_ne hp.2.1 _ _).trans (preserve p hp.1)))
    · obtain ⟨t,stop,ok,ti,to_,frame⟩:=native_commit_compact_majority_child.1 R g d v u low room dfit start common
      have math : step=⟨d-v.offset,none,0⟩ := by
        dsimp only [step]
        rw [←rule.1]
        unfold AbsoluteMajorityWindow.branch
        change (if d < (AbsoluteMajorityWindow.raw keys mid).length then _ else _) = _
        rw [medEq,if_neg active]
      have go : BEval R (march back) u 3 t := .no ⟨absValue.2,med.2⟩ (by rw [absValue.1,med.1];omega) stop
      refine ⟨i+3,t,?_,.seq endpoints go,?_,ti.trans ip,to_.trans ot,?_,good⟩
      · rw [math]
        simp only [Nat.mul_zero,Nat.add_zero]
        omega
      · have eq : v.offset+(d-v.offset)=d := by omega
        simpa [NativeCompactMajorityStep.State,math,result,eq] using ok
      · intro p hp
        exact (frame p hp.2.2.2).trans (preserve p hp.1)
  · intro back
    have ep:=native_load_compact_majority_endpoints.2 back
    have bounds:=native_search_both_catalog_prefix_bounds.2 back
    obtain ⟨halt,choose⟩:=native_commit_compact_majority_child.2.2
    have test : 64+(value 26).need ≤ 128 ∧ 65+medianLength.need ≤ 128 := by
      dsimp [value,slot,medianLength,Expr.need]
      decide
    have setup : threshold.room := by
      dsimp [threshold,NativeRopePrefix.put,value,slot,Cmd.room,Expr.need]
      decide
    exact ⟨ep,test,⟨setup,bounds,choose⟩,halt⟩
