-- Prove2me | solution 1 for DynApproxIdx.Main.native_exact_raw_query_search
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:44:17.884331+00:00
-- url     : https://prove2.me/submissions/40d452b7-b44c-47ec-a532-37ba946d9b2f

import Definitions.hex_bd.hex_c1.Def_DynApproxIdx_Main_NativeRawSearch
import Theorems.hex_b5.hex_77.Thm_DynApproxIdx_Main_native_raw_approximate_match_at_start
import Theorems.hex_55.hex_76.Thm_DynApproxIdx_Main_exact_raw_query_answers
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeRawSearch
open DynApproxIdx.Main.NativeApproximatePath (Job paths reads)
open DynApproxIdx.Main.NativeRawApproximateStart (Ready)
open DynApproxIdx.Main.NativeFragmentSplit (assigns)
open DynApproxIdx.Main.ShortWindow (canEdit)
open DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private abbrev Plan := List (ℕ×Expr×ℕ)
private def committed : Plan → NatState → NatState
  | [],s=>s
  | (r,_,v)::ps,s=>committed ps (s.put r v)
private def accepted (R:ℕ) : Plan → NatState → Prop
  | [],_=>True
  | (r,e,v)::ps,s=>e.eval s.mem=v ∧ e.small R s.mem ∧ accepted R ps (s.put r v)
private def cmdPlan (a:Plan) := assigns (a.map (fun v=>(v.1,v.2.1)))
private theorem planEval {R} (a:Plan) (s:NatState) (ok:accepted R a s) :
    BEval R (cmdPlan a) s a.length (committed a s) := by
  induction a generalizing s with
  | nil=>exact .skip _
  | cons h t ih=>
    obtain ⟨r,e,x⟩:=h;obtain ⟨eq,b,next⟩:=ok
    have fst:BEval R (.set r e) s 1 (s.put r x):=by rw [←eq];exact .set b
    change BEval R (.seq (.set r e) (cmdPlan t)) s (t.length+1) (committed t (s.put r x))
    rw [Nat.add_comm];exact Executes.seq fst (ih _ next)
private theorem planFrame (a:Plan) (s:NatState) : let u:=committed a s
    u.input=s.input ∧ u.output=s.output ∧ ∀j,(∀k∈a,j≠k.1) → u.mem j=s.mem j:=by
  induction a generalizing s with
  | nil=>exact ⟨rfl,rfl,fun _ _=>rfl⟩
  | cons h t ih=>
    obtain ⟨r,e,x⟩:=h;obtain ⟨ip,ot,keep⟩:=ih (s.put r x)
    refine ⟨ip,ot,?_⟩;intro j nj
    apply (keep j (fun k h=>nj _ (by simp [h]))).trans
    have diff:j≠r:=nj (r,e,x) (List.mem_cons_self ..)
    simp [NatState.put,Function.update_of_ne diff]


private structure Frame (q : ℕ) (s d : NatState) : Prop where
  inp : d.input=s.input
  mem : ∀j,j ∉ NativeRawSearch.scratch → (j < q+10 ∨ q+28 ≤ j) → d.mem j=s.mem j

private theorem Frame.id {q} (s : NatState) : Frame q s s := ⟨rfl,fun _ _ _=>rfl⟩
private theorem Frame.join {q s u d} (a : Frame q s u) (b : Frame q u d) : Frame q s d :=
  ⟨b.inp.trans a.inp,fun j ex range=>(b.mem j ex range).trans (a.mem j ex range)⟩
private theorem Frame.reg {q s d} (f : Frame q s d) (low : 128 ≤ q) (j : ℕ) (small : j < 64)
    (ex : j ∉ NativeRawSearch.scratch) : d.mem j=s.mem j :=
  f.mem j ex (Or.inl (by omega))
private theorem Frame.heap {q s d} (f : Frame q s d) (j : ℕ) (lo : 128 ≤ j) (hi : j < q) : d.mem j=s.mem j := by
  refine f.mem j ?_ (Or.inl (by omega))
  simp [NativeRawSearch.scratch,NativeRawApproximatePath.scratch]
  omega

private theorem keptArgs {q s d k m n report} (low : 128 ≤ q) (f : Frame q s d) (a : Args s k m n report) :
    Args d k m n report := ⟨(f.reg low 0 (by decide) (by decide)).trans a.credit,
      (f.reg low 1 (by decide) (by decide)).trans a.pattern,
      (f.reg low 2 (by decide) (by decide)).trans a.text,(f.reg low 4 (by decide) (by decide)).trans a.reportAll⟩

private theorem keptReady {R q a b P T edit s d} (low : 128 ≤ q) (f : Frame q s d) (base : Ready R q a b P T edit s) :
    Ready R q a b P T edit d := by
  refine ⟨⟨(f.reg low 16 (by decide) (by decide)).trans base.first,
    (f.reg low 17 (by decide) (by decide)).trans base.second,
    (f.reg low 31 (by decide) (by decide)).trans base.canEdit,
    base.firstLow,base.secondLow,base.firstHigh,base.secondHigh,base.lettersA,base.lettersB,?_,?_⟩,
    (f.reg low 37 (by decide) (by decide)).trans base.temp⟩
  · intro j bound
    exact (f.heap (a+j) (by have := base.firstLow;omega) (by have := base.firstHigh;omega)).trans (base.wordsA j bound)
  · intro j bound
    exact (f.heap (b+j) (by have := base.secondLow;omega) (by have := base.secondHigh;omega)).trans (base.wordsB j bound)

private theorem regFrame {q} (s : NatState) (x : ℕ) : Frame q s (s.put 3 x) := by
  refine ⟨rfl,fun j ex _=>?_⟩
  have ne : j≠3 := fun eq=>ex (eq ▸ (by decide : 3 ∈ NativeRawSearch.scratch))
  simp [NatState.put,Function.update_of_ne ne]

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop := e.eval s.mem=x ∧ e.small R s.mem
private theorem vr {R} (s : NatState) (r : ℕ) {x : ℕ} (small : r < 64) (eq : s.mem r=x) (ok : x < R) :
    val R s (reg r) x := ⟨eq,Or.inl small,eq ▸ ok⟩

private theorem seekValue {R n k m report} (s : NatState) (arg : Args s k m n report) (limit : n+1 < R) :
    val R s (reg 2+1) (n+1) := by
  refine ⟨?_,(vr s 2 (by decide) arg.text (by omega)).2,?_⟩
  · change s.mem 2+1=n+1;rw [arg.text]
  · change 1 < R;omega

private def preparePlan (k m n i : ℕ) : Plan :=
  [(19,0,0),(20,reg 3,i),(62,reg 1,m),(63,reg 2-reg 3,n-i),(60,reg 0,k),(61,0,0)]

private theorem prepared {R q k m n i report} (s : NatState) (arg : Args s k m n report)
    (idx : s.mem 3=i) (le : i ≤ n) (nfit : n+1 < R) (kfit : k < R) (mfit : m < R) :
    let d:=committed (preparePlan k m n i) s
    BEval R prepare s 6 d ∧ Job d 0 i m (n-i) k 0 ∧ d.mem 3=i ∧ d.output=s.output ∧ Frame q s d := by
  intro d
  let pl:=preparePlan k m n i
  obtain ⟨c,p,t,h⟩:=arg
  have run : BEval R prepare s 6 d := planEval pl s (by
    dsimp only [pl,preparePlan,accepted,HSub.hSub,Sub.sub]
    simp [Expr.eval,Expr.small,Op.nat,NatState.put,Outside,c,p,t,idx,kfit,mfit]
    omega)
  obtain ⟨ip,ot,preserve⟩:=planFrame pl s
  refine ⟨run,?_,?_,ot,⟨ip,?_⟩⟩
  · constructor <;>simp [d,preparePlan,committed,NatState.put]
  · simpa [d,preparePlan,committed,NatState.put] using idx
  · intro j ex _
    refine preserve j (fun v mem eq=>ex ?_)
    simp [pl,preparePlan] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only at eq <;> subst j <;> decide

private def nextIndex (ok report : Bool) (n i : ℕ) := if ok && !report then n+1 else i+1

private theorem publishRun {R q n k m report} (s : NatState) (arg : Args s k m n report) (i : ℕ) (ok : Bool)
    (idx : s.mem 3=i) (le : i ≤ n) (lim : n+1 < R) (bit : s.mem 6=(if ok then 1 else 0)) :
    ∃ (j : ℕ) (d : NatState),j ≤ 4 ∧ BEval R publish s j d ∧ d.mem 3=nextIndex ok report n i ∧
      d.output=(if ok then s.output++[i] else s.output) ∧ Frame q s d := by
  have gate : (0:Expr).small R s.mem := by change 0<R;omega
  have ix:=vr s 3 (by decide) idx (by omega:i<R)
  have limval:=seekValue s arg lim
  have iNext (v : NatState) (atI : v.mem 3=i) : BEval R (incr 3) v 1 (v.put 3 (i+1)) := by
    have rhs : (reg 3+1:Expr).eval v.mem=i+1 := by change v.mem 3+1=i+1;rw [atI]
    rw [←rhs]
    exact .set ⟨(vr v 3 (by decide) atI (by omega:i<R)).2,by change 1<R;omega⟩
  cases ok with
  | false =>
    have zero := vr s 6 (by decide) bit (by omega:0<R)
    exact ⟨2,s.put 3 (i+1),by decide,.no ⟨gate,zero.2⟩ (by rw [zero.1];exact le_rfl) (iNext s idx),
      by simp [NatState.put,nextIndex],rfl,regFrame s _⟩
  | true =>
    have one := vr s 6 (by decide) bit (by omega:1<R)
    let u : NatState := {s with output := s.output++[i]}
    have emit : BEval R (.write (reg 3)) s 1 u := by
      change BEval R _ s 1 {s with output := s.output++[i]}
      rw [←ix.1];exact .write ix.2
    have uf : Frame q s u := ⟨rfl,fun _ _ _=>rfl⟩
    have nofit : (if report then 1 else 0) < R := by split <;> omega
    have mark:=vr u 4 (by decide) arg.reportAll nofit
    have zero : (0:Expr).small R u.mem := gate
    cases report with
    | false =>
      have setEnd : BEval R (.set 3 (reg 2+1)) u 1 (u.put 3 (n+1)) := by
        have eval : (reg 2+1:Expr).eval u.mem=n+1 := limval.1
        rw [←eval];exact .set limval.2
      have actual : BEval R reportHit s 3 (u.put 3 (n+1)) :=
        .seq emit (.no ⟨zero,mark.2⟩ (by rw [mark.1];exact le_rfl) setEnd)
      exact ⟨4,u.put 3 (n+1),le_rfl,.yes ⟨gate,one.2⟩ (by rw [one.1];change 0 < 1;decide) actual,
        by simp [NatState.put,nextIndex],rfl,uf.join (regFrame u _)⟩
    | true =>
      have actual : BEval R reportHit s 3 (u.put 3 (i+1)) :=
        .seq emit (.yes ⟨zero,mark.2⟩ (by rw [mark.1];change 0 < 1;decide) (iNext u idx))
      exact ⟨4,u.put 3 (i+1),le_rfl,.yes ⟨gate,one.2⟩ (by rw [one.1];change 0 < 1;decide) actual,
        by simp [NatState.put,nextIndex],rfl,uf.join (regFrame u _)⟩

private theorem answersCons (k i f : ℕ) (P T : List ℕ) (κ : QKind) :
    answersFrom k P T κ i (f+1) =
      if hit k P T κ i && !(reportingKind κ) then [i]
      else (if hit k P T κ i then [i] else []) ++ answersFrom k P T κ (i+1) f := by
  cases h:hit k P T κ i <;> cases r:reportingKind κ <;>
    simp [answersFrom,matchesFrom,List.range'_succ,List.filter_cons,h,r]

private theorem scan {R tmp a b k : ℕ} {P T : List ℕ} {κ : QKind}
    (fuel i : ℕ) (s : NatState) (low : 128 ≤ tmp) (room : tmp+28 < R) (kfit : k < R)
    (scripts : paths (canEdit κ) k < R) (left : i+fuel=T.length+1)
    (base : Ready R tmp a b P T (canEdit κ) s) (arg : Args s k P.length T.length (reportingKind κ)) (cursor : s.mem 3=i) :
    ∃ (cost : ℕ) (d : NatState),cost ≤ (NativeRawApproximateStart.work P.length k (canEdit κ)+14)*fuel+1 ∧
      BEval R NativeRawSearch.loop s cost d ∧ d.output=s.output++answersFrom k P T κ i fuel ∧ Frame tmp s d := by
  have nfit : T.length+1 < R := by have := base.secondHigh;omega
  have mfit : P.length < R := by have := base.firstHigh;omega
  let charge := NativeRawApproximateStart.work P.length k (canEdit κ)+14
  induction fuel generalizing i s with
  | zero =>
    have cv := vr s 3 (by decide) cursor (by omega:i<R)
    have lim := seekValue s arg nfit
    have done : BEval R NativeRawSearch.loop s 1 s := .stop ⟨cv.2,lim.2⟩ (by rw [cv.1,lim.1];omega)
    exact ⟨1,s,by simp,done,by simp [answersFrom,matchesFrom],Frame.id s⟩
  | succ f ih =>
    have le : i ≤ T.length := by omega
    have cv := vr s 3 (by decide) cursor (by omega:i<R)
    have lim := seekValue s arg nfit
    let u:=committed (preparePlan k P.length T.length i) s
    obtain ⟨pre,job,cu,uout,uf⟩:=prepared (q:=tmp) s arg cursor le nfit kfit mfit
    obtain ⟨j,v,bound,test,ok,vin,vout,vkeep,vbase⟩:=native_raw_approximate_match_at_start.1.1 R tmp a b 0 i
      P.length (T.length-i) k 0 P T (canEdit κ) u low room kfit scripts (by omega) (by omega) (keptReady low uf base) job
    have vf : Frame tmp u v := ⟨vin,fun pos ex range=>vkeep pos (fun h=>ex (Finset.mem_insert_of_mem h)) range⟩
    have cv2 : v.mem 3=i := (vkeep 3 (by decide) (Or.inl (by omega))).trans cu
    have bit : v.mem 6=(if hit k P T κ i then 1 else 0) := by simpa [hit] using ok
    obtain ⟨h,w,hb,pub,idx,obt,wf⟩:=publishRun v (keptArgs low (uf.join vf) arg) i (hit k P T κ i) cv2 le nfit bit
    have one : BEval R NativeRawSearch.step s (6+(j+h)) w := .seq pre (.seq test pub)
    have reach := uf.join (vf.join wf)
    have wa:=keptArgs low reach arg
    have positive : (reg 3).eval s.mem < (reg 2+1).eval s.mem := by rw [cv.1,lim.1];omega
    by_cases early : (hit k P T κ i && !(reportingKind κ))=true
    · have hith : hit k P T κ i=true := by cases h:hit k P T κ i <;> simp [h] at early ⊢
      have wi : w.mem 3=T.length+1 := by simpa [nextIndex,early] using idx
      have last := vr w 3 (by decide) wi nfit
      have high := seekValue w wa nfit
      have endLoop : BEval R NativeRawSearch.loop w 1 w := .stop ⟨last.2,high.2⟩ (by rw [last.1,high.1])
      refine ⟨1+(6+(j+h))+1,w,?_,.more ⟨cv.2,lim.2⟩ positive one endLoop,?_,reach⟩
      · rw [Nat.mul_succ];omega
      · rw [answersCons,if_pos early,obt,if_pos hith,vout,uout]
    · have wi : w.mem 3=i+1 := by simpa [nextIndex,early] using idx
      obtain ⟨t,d,time,rest,out,df⟩:=ih (i+1) w (by omega) (keptReady low reach base) wa wi
      refine ⟨1+(6+(j+h))+t,d,?_,.more ⟨cv.2,lim.2⟩ positive one rest,?_,reach.join df⟩
      · rw [Nat.mul_succ];omega
      · rw [answersCons,if_neg early,out,obt,vout,uout]
        split <;> simp [List.append_assoc]

private theorem natural : NativeRawSearch.Natural := by
  constructor
  · intro R tmp a b k P T κ s low room kfit scripts base arg
    let initial:=s.put 3 0
    have run : BEval R (.set 3 0) s 1 initial := .set (by change 0<R;omega)
    have init : Frame tmp s initial := regFrame s 0
    obtain ⟨j,d,bound,rest,out,df⟩:=scan (T.length+1) 0 initial low room kfit scripts (by omega)
      (keptReady low init base) (keptArgs low init arg) (by simp [initial,NatState.put])
    have final:=init.join df
    exact ⟨1+j,d,by unfold NativeRawSearch.work;omega,.seq run rest,final.inp,out,final.mem,keptReady low final base⟩
  · have kernel:=native_raw_approximate_match_at_start.1.2
    dsimp only [NativeRawSearch.program,NativeRawSearch.loop,NativeRawSearch.step,prepare,publish,reportHit,assigns,incr,Cmd.room,Expr.need]
    (repeat' first | exact kernel | apply And.intro) <;> decide

private theorem physical : NativeRawSearch.Physical := by
  intro σ bits tmp a b k P T κ s low room kfit scripts base arg wide R η pc c atPC code start
  obtain ⟨i,d,bd,run,ip,out,keep,_⟩:=natural.1 _ _ _ _ _ P T κ s low room kfit scripts base arg
  obtain ⟨j,jb,endP,syn,early,charged⟩:=native_command_link NativeRawSearch.program natural.2 σ bits wide s d i run R η pc c atPC code start
  exact ⟨j,_,jb.trans (Nat.mul_le_mul_left _ bd),exact_raw_query_answers.2 k P T κ,endP,
    syn.input.trans (ip.trans start.input.symm),syn.output.trans (by rw [out,←start.output];rfl),
    fun p ext nr rg=>BitVec.eq_of_toNat_eq ((syn.mem p ext).trans ((keep p nr rg).trans (start.mem p ext).symm)),
    fun b hb=>(early b hb).2.2,charged⟩

theorem solution : NativeRawSearch.Natural ∧ NativeRawSearch.Physical := by
  exact ⟨natural,physical⟩
