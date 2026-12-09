-- Prove2me | solution 1 for DynApproxIdx.Main.native_collect_anchor_plane
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:25:39.034299+00:00
-- url     : https://prove2.me/submissions/ec444d96-9056-46da-b67b-7f7c367617ab

import Theorems.hex_3f.hex_1a.Thm_DynApproxIdx_Main_RangeTree_RAM_report_bounded_trace
import Theorems.hex_c8.hex_f5.Thm_DynApproxIdx_Main_RangeTree_canonical_rank_cover
import Definitions.hex_a0.hex_47.Def_DynApproxIdx_Main_AnchorReportBuffer
import Definitions.hex_a0.hex_0a.Def_DynApproxIdx_Main_RangeTableArenas
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.RangeTableArenas
open DynApproxIdx.Main.BuildingRangeTables DynApproxIdx.Main.AnchorReportBuffer
set_option maxHeartbeats 1500000
private theorem addrHigh {e:Expr} (h:addressForm e=true) (m:ℕ→ℕ):128 ≤ e.eval m:=by
  cases e with
  | bin op a b =>
    cases op <;> try contradiction
    cases a <;> try contradiction
    rename_i n
    change decide (128 ≤ n)=true at h
    change 128 ≤ n+b.eval m
    have :=of_decide_eq_true h;omega
  | _ => contradiction
private theorem cellHigh (base bank a:ℕ):128 ≤ cell base bank a:=by unfold cell;omega
private theorem inject {base bank a b:ℕ} : cell base bank a=cell base bank b ↔ a=b:=by simp [cell,Nat.pair_eq_pair]
private theorem evalIndex {base bank R:ℕ} {e:Expr} {s t:NatState} (ctx:Image base bank s t)
    (bnd:base<R) (slot:bank<R) (hr:128<R) (safe:e.small R t.mem):
    (index e).eval t.mem=cell base bank (e.eval t.mem) ∧ (index e).small R t.mem:=by
  constructor
  · simp [index,Expr.eval,Op.nat,ctx.baseReg,ctx.bankReg,cell]
  · change ((_ ∧ _) ∧ _) ∧ (_ ∧ _) ∧ _
    exact ⟨⟨⟨Or.inl (by decide),ctx.baseReg ▸ bnd⟩,hr⟩,⟨Or.inl (by decide),ctx.bankReg ▸ slot⟩,safe⟩
private theorem translatedValue {base bank R:ℕ} (e:Expr) {s t:NatState} (ctx:Image base bank s t)
    (bnd:base<R) (slot:bank<R) (hr:128<R) (good:separated e=true) (sm:e.small R s.mem):
    (embed e).eval t.mem=e.eval s.mem ∧ (embed e).small R t.mem:=by
  induction e with
  | lit n=>exact ⟨rfl,sm⟩
  | reg r=>
    have h:r<58:=by simpa [separated] using good
    have eq:=ctx.reg r h
    exact ⟨eq,sm.1,eq ▸ sm.2⟩
  | bin op a b ia ib=>
    obtain ⟨aok,bok⟩:=Bool.and_eq_true_iff.mp good
    obtain ⟨ea,sa⟩:=ia aok sm.1
    obtain ⟨eb,sb⟩:=ib bok sm.2
    exact ⟨congrArg₂ op.nat ea eb,sa,sb⟩
  | load a ia=>
    obtain ⟨heap,sep⟩:=Bool.and_eq_true_iff.mp good
    obtain ⟨ea,sa⟩:=ia sep sm.1
    obtain ⟨indexEq,indexFit⟩:=evalIndex ctx bnd slot hr sa
    rw [ea] at indexEq
    have high:=addrHigh heap s.mem
    have word:=ctx.heap _ high
    change t.mem ((index (embed a)).eval t.mem)=s.mem (a.eval s.mem) ∧ _
    refine ⟨indexEq ▸ word,indexFit,Or.inr (indexEq ▸ cellHigh ..),?_⟩
    rw [indexEq,word];exact sm.2.2
private theorem writeReg {s t:NatState} {base bank r v:ℕ} (img:Image base bank s t) (rr:r<58):
    Image base bank (s.put r v) (t.put r v) ∧ ∀j,Untouched base bank j → (t.put r v).mem j=t.mem j:=by
  have other {i} (h:i≠r):(t.put r v).mem i=t.mem i:=by simp [NatState.put,Function.update_of_ne h]
  refine ⟨⟨img.input,img.output,(other (by omega)).trans img.baseReg,(other (by omega)).trans img.bankReg,?_,?_⟩,fun i h=>other (by have :=h.1;omega)⟩
  · intro j hj;by_cases eq:j=r
    · simp [NatState.put,eq]
    · simp [NatState.put,Function.update_of_ne eq,img.reg _ hj]
  · intro a ha
    have high:=cellHigh base bank a
    simp [NatState.put,Function.update_of_ne (show cell base bank a≠r by omega),Function.update_of_ne (show a≠r by omega),img.heap a ha]
private structure Stored (base bank buf:ℕ) (xs ys:List ℕ) (s t:NatState) : Prop where
  img:Image base bank (transcripts s xs ys) t
  buffer:t.mem 60=buf
  saved:Saved base buf t s.output
private theorem appendPtr {base bank buf R:ℕ} {xs ys:List ℕ} {s t:NatState}
    (ctx:Stored base bank buf xs ys s t) (b:base<R) (f:buf<R) (n:s.output.length<R) (hr:128<R):
    pointer.eval t.mem=bufferSlot base buf s.output.length ∧ pointer.small R t.mem:=by
  constructor
  · simp [pointer,Expr.eval,Op.nat,bufferSlot,cell,ctx.img.baseReg,ctx.buffer,ctx.saved.1]
  · exact ⟨⟨⟨Or.inl (by decide),ctx.img.baseReg ▸ b⟩,hr⟩,⟨Or.inl (by decide),ctx.buffer ▸ f⟩,hr,⟨Or.inl (by decide),ctx.saved.1 ▸ n⟩⟩
private theorem grow {base bank buf R:ℕ} {xs ys:List ℕ} {s t:NatState}
    (ctx:Stored base bank buf xs ys s t) (b:base<R) (k:bank<R) (f:buf<R) (ne:bank≠buf) (n:s.output.length<R) (hr:128<R)
    (e:Expr) (ok:separated e=true) (sm:e.small R s.mem):
    ∃v,BEval R (collect (.write e)) t 2 v ∧ Stored base bank buf xs ys {s with output:=s.output++[e.eval s.mem]} v ∧
      ∀j,Unwritten base buf (s.output.length+1) j → v.mem j=t.mem j:=by
  let val:=e.eval s.mem
  let len:=s.output.length
  let p:=bufferSlot base buf len
  let a:=t.put p val
  let v:=a.put 61 (len+1)
  have ext:128 ≤ p:=cellHigh ..
  obtain ⟨ee,fe⟩:=translatedValue e ctx.img b k hr ok sm
  obtain ⟨ep,fp⟩:=appendPtr ctx b f n hr
  have wr:BEval R (.store pointer (embed e)) t 1 a:=by
    change BEval _ _ _ _ (t.put (bufferSlot base buf s.output.length) (e.eval s.mem))
    change (embed e).eval t.mem=e.eval s.mem at ee
    rw [←ee,←ep];exact .store fp (Or.inr (ep ▸ ext)) fe
  have a61:a.mem 61=len:=by simpa [a,NatState.put,Function.update_of_ne (by omega : 61≠p)] using ctx.saved.1
  have inc:BEval R (incr 61) a 1 v:=by
    change BEval _ (.set 61 (.reg 61+1)) a 1 (a.put 61 (len+1))
    rw [←a61];exact .set ⟨⟨Or.inl (by decide),a61 ▸ n⟩,by change 1<R;omega⟩
  have away (j:ℕ) (nr:j≠61) (np:j≠p):v.mem j=t.mem j:=by simp [v,a,NatState.put,Function.update_of_ne nr,Function.update_of_ne np]
  have low (j:ℕ) (hj:j≤60):v.mem j=t.mem j:=away _ (by omega) (by omega)
  refine ⟨v,.seq wr inc,⟨⟨ctx.img.input,ctx.img.output,(low _ (by decide)).trans ctx.img.baseReg,
    (low _ (by decide)).trans ctx.img.bankReg,fun r h=>(low r (by omega)).trans (ctx.img.reg r h),?_⟩,
    (low _ le_rfl).trans ctx.buffer,?_,?_⟩,?_⟩
  · intro j hj
    have big:=cellHigh base bank j
    have dis:cell base bank j≠p:=by simp [p,bufferSlot,cell,Nat.pair_eq_pair,ne]
    exact (away _ (by omega) dis).trans (ctx.img.heap j hj)
  · simp [v,NatState.put,len]
  · intro j x had
    change (s.output++[val])[j]?=some x at had
    by_cases h:j<s.output.length
    · rw [List.getElem?_append_left h] at had
      have big:=cellHigh base buf (128+j)
      have dis:bufferSlot base buf j≠p:=by simp [p,bufferSlot,cell,Nat.pair_eq_pair,len,Nat.ne_of_lt h]
      exact (away _ (by change cell base buf (128+j)≠61;omega) dis).trans (ctx.saved.2 j x had)
    · have eq:j=len:=by have z: j<(s.output++[val]).length:=(List.getElem?_eq_some_iff.mp had).choose;simp at z;dsimp [len];omega
      subst j
      have vx:val=x:=by simpa [len] using had
      change v.mem p=x
      simp [v,a,NatState.put,Function.update_of_ne (by omega : p≠61),vx]
  · intro j h
    exact away _ (by have:=h.1;omega) (h.2 len (by dsimp only [len];omega))
private theorem outputMono {R c s n t} (tr:BEval R c s n t) : s.output.length ≤ t.output.length:=by
  induction tr with
  | seq _ _ a b | more _ _ _ _ a b=>exact a.trans b
  | yes _ _ _ ih | no _ _ _ ih=>exact ih
  | write=>simp
  | _=>exact le_rfl
private theorem weaken {b buf n m j:ℕ} (h:Unwritten b buf m j) (le:n ≤ m):Unwritten b buf n j:=
  ⟨h.1,fun i hi=>h.2 i (hi.trans_le le)⟩
private theorem collecting {base bank buf R:ℕ} {xs ys:List ℕ}
    (bb:base<R) (bk:bank<R) (bf:buf<R) (ne:bank≠buf) (hr:128<R)
    {c:Cmd} {s u:NatState} {n:ℕ} (tr:BEval R c s n u) (ok:permits c=true) (ro:readOnly c=true)
    (endRoom:u.output.length<R) (t:NatState) (ctx:Stored base bank buf xs ys s t) :
    ∃h v,BEval R (collect c) t h v ∧ h ≤ 2*n ∧ Stored base bank buf xs ys u v ∧
      ∀j,Unwritten base buf u.output.length j → v.mem j=t.mem j:=by
  induction tr generalizing t with
  | skip s=>exact ⟨0,t,.skip _,le_rfl,ctx,by simp⟩
  | read=>contradiction
  | store=>contradiction
  | @write e s sm=>
    obtain ⟨v,run,after,frame⟩:=grow ctx bb bk bf ne (by change (s.output++[_]).length<R at endRoom;simp at endRoom;omega) hr e ok sm
    exact ⟨2,v,run,le_rfl,after,by simpa using frame⟩
  | @set r e s sm=>
    obtain ⟨rr,es⟩:=Bool.and_eq_true_iff.mp ok
    have low:r<58:=of_decide_eq_true rr
    obtain ⟨eq,h⟩:=translatedValue e ctx.img bb bk hr es sm
    let x:=e.eval s.mem
    let v:=t.put r x
    have run:BEval R (.set r (embed e)) t 1 v:=by
      change BEval _ _ _ _ (t.put r (e.eval s.mem));change (embed e).eval t.mem=e.eval s.mem at eq
      rw [←eq];exact .set h
    have img:Image base bank (transcripts (s.put r x) xs ys) v:=(writeReg (v:=x) ctx.img low).1
    have keep (j:ℕ) (ne:j≠r):v.mem j=t.mem j:=by simp [v,NatState.put,Function.update_of_ne ne]
    exact ⟨1,v,run,by decide,⟨img,(keep _ (by omega)).trans ctx.buffer,(keep _ (by omega)).trans ctx.saved.1,
      fun j i h=>(keep _ (by have:=cellHigh base buf (128+j);change cell base buf (128+j)≠r;omega)).trans (ctx.saved.2 j i h)⟩,
      fun j h=>keep j (by have:=h.1;omega)⟩
  | seq left right il ir=>
    obtain ⟨lo,ri⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨lr,rr⟩:=Bool.and_eq_true_iff.mp ro
    obtain ⟨a,v,one,ba,mid,fr⟩:=il lo lr ((outputMono right).trans_lt endRoom) t ctx
    obtain ⟨b,w,two,bb,last,fs⟩:=ir ri rr endRoom v mid
    exact ⟨a+b,w,.seq one two,by omega,last,fun j h=>(fs j h).trans (fr j (weaken h (outputMono right)))⟩
  | yes safe test next ih=>
    simp only [permits,Bool.and_eq_true] at ok
    obtain ⟨ea,sa⟩:=translatedValue _ ctx.img bb bk hr ok.1.1.1 safe.1
    obtain ⟨eb,sb⟩:=translatedValue _ ctx.img bb bk hr ok.1.1.2 safe.2
    obtain ⟨j,u,run,bound,last,fr⟩:=ih ok.1.2 (Bool.and_eq_true_iff.mp ro).1 endRoom t ctx
    exact ⟨_,u,.yes ⟨sa,sb⟩ (ea ▸ eb ▸ test) run,by omega,last,fr⟩
  | no safe test next ih=>
    simp only [permits,Bool.and_eq_true] at ok
    obtain ⟨ea,sa⟩:=translatedValue _ ctx.img bb bk hr ok.1.1.1 safe.1
    obtain ⟨eb,sb⟩:=translatedValue _ ctx.img bb bk hr ok.1.1.2 safe.2
    obtain ⟨j,u,run,bound,last,fr⟩:=ih ok.2 (Bool.and_eq_true_iff.mp ro).2 endRoom t ctx
    exact ⟨_,u,.no ⟨sa,sb⟩ (ea ▸ eb ▸ test) run,by omega,last,fr⟩
  | stop safe test=>
    simp only [permits,Bool.and_eq_true] at ok
    obtain ⟨ea,sa⟩:=translatedValue _ ctx.img bb bk hr ok.1.1 safe.1
    obtain ⟨eb,sb⟩:=translatedValue _ ctx.img bb bk hr ok.1.2 safe.2
    exact ⟨1,t,.stop ⟨sa,sb⟩ (ea ▸ eb ▸ test),by decide,ctx,by simp⟩
  | more safe test body tail ib it=>
    have full:=ok
    simp only [permits,Bool.and_eq_true] at ok
    obtain ⟨ea,sa⟩:=translatedValue _ ctx.img bb bk hr ok.1.1 safe.1
    obtain ⟨eb,sb⟩:=translatedValue _ ctx.img bb bk hr ok.1.2 safe.2
    obtain ⟨a,v,one,ba,mid,fr⟩:=ib ok.2 ro ((outputMono tail).trans_lt endRoom) t ctx
    obtain ⟨b,w,two,bb,last,fs⟩:=it full ro endRoom v mid
    exact ⟨_,w,.more ⟨sa,sb⟩ (ea ▸ eb ▸ test) one two,by omega,last,fun j h=>(fs j h).trans (fr j (weaken h (outputMono tail)))⟩

open DynApproxIdx.Main.AnchorPlaneRows DynApproxIdx.Main.AnchorPlaneOperations
set_option maxRecDepth 8192
private theorem high (b k a:ℕ):128 ≤ cell b k a:=by unfold cell;omega
private theorem addrHi (f l b j:ℕ):128 ≤ addr f l b j:=by unfold addr;omega
private theorem extract {base bank:ℕ} {t:NatState} (b:t.mem 59=base) (k:t.mem 58=bank) :
    Image base bank (localState base bank t) t:=by
  refine ⟨rfl,rfl,b,k,?_,?_⟩
  · intro j h;simp [localState,show j<128 by omega]
  · intro a ha;simp [localState,Nat.not_lt_of_ge ha]
private theorem liftLayout {base bank:ℕ} {s t:NatState} {pts:Points} {S:Set ℕ}
    (img:Image base bank s t) (rep:Layout s.mem pts S):Layout (localState base bank t).mem pts S:=by
  have field (f l b i:ℕ):(localState base bank t).mem (addr f l b i)=s.mem (addr f l b i):=by
    simp [localState,Nat.not_lt_of_ge (addrHi f l b i),img.heap _ (addrHi ..)]
  have four:(localState base bank t).mem 4=s.mem 4:=img.reg 4 (by decide)
  simpa only [Layout,field,four] using rep
private noncomputable instance decRoom (c:Cmd):Decidable c.room:=by
  induction c <;>simp only [Cmd.room] <;>infer_instance
private theorem rankReport (pts : Points) (S : Set ℕ) (a b c d lo hi : ℕ) (out : List ℕ)
    (hhi : hi ≤ pts.length)
    (hx : ∀ i < pts.length, (lo ≤ (xOrder pts).idxOf i ∧ (xOrder pts).idxOf i < hi) ↔
      (a ≤ (point pts i).1 ∧ (point pts i).1 ≤ b))
    (hcounts : ∀ i, out.count i =
      catalogHits pts S (cover (height pts.length + 1) 0 lo hi) c d i) :
    ((cover (H pts.length) 0 lo hi).length ≤ 2*H pts.length) ∧
    out.Nodup ∧ (∀ i, i ∈ out ↔ i ∈ inRect pts S a b c d) ∧
    out.length ≤ pts.length := by
  classical
  have hb : hi < 2 ^ (height pts.length + 1) := by
    have := Nat.le_pow_clog (b := 2) (by decide) (max 1 pts.length)
    rw [pow_succ]
    change hi < 2 ^ Nat.clog 2 (max 1 pts.length) * 2
    have hp := Nat.two_pow_pos (Nat.clog 2 (max 1 pts.length))
    omega
  obtain ⟨hlen, hcov⟩ := canonical_rank_cover _ 0 lo hi hb
  have count_eq (i : ℕ) : out.count i = if i ∈ inRect pts S a b c d then 1 else 0 := by
    rw [hcounts, catalogHits]
    by_cases h : i < pts.length
    · have hrect : i ∈ inRect pts S a b c d ↔
          i ∈ S ∧ a ≤ (point pts i).1 ∧ (point pts i).1 ≤ b ∧
            c ≤ (point pts i).2.1 ∧ (point pts i).2.1 ≤ d := by
        simp only [inRect, Set.mem_ofPred_eq, List.getElem?_eq_getElem h, Option.some.injEq,
          exists_eq_left', point, Option.getD_some]
      simp only [h, true_and, hcov, pow_zero, Nat.div_one, hx i h, hrect]
      by_cases hs : i ∈ S <;> by_cases hy : c ≤ (point pts i).2.1 ∧ (point pts i).2.1 ≤ d <;>
        by_cases xx : a ≤ (point pts i).1 ∧ (point pts i).1 ≤ b <;>
        simp_all only [and_true, and_false, if_true, if_false]
    · have hn : i ∉ inRect pts S a b c d := by simp [inRect, List.getElem?_eq_none (by omega : pts.length ≤ i)]
      simp [h, hn]
  have hnd : out.Nodup := List.nodup_iff_count.mpr (fun i => by rw [count_eq]; split <;> decide)
  have hmem (i : ℕ) : i ∈ out ↔ i ∈ inRect pts S a b c d := by
    rw [← List.count_pos_iff, count_eq]
    by_cases hm : i ∈ inRect pts S a b c d <;> simp [hm]
  have sub : out.toFinset ⊆ Finset.range pts.length := by
    intro i hi
    have hm := (hmem i).mp (List.mem_toFinset.mp hi)
    by_contra! h
    simpa [inRect,List.getElem?_eq_none (by simpa using h)] using hm
  exact ⟨hlen,hnd,hmem,by simpa [List.toFinset_card_of_nodup hnd] using Finset.card_le_card sub⟩
private theorem unRead {R n r x:ℕ} (body:Cmd) (s t:NatState) (xs:List ℕ) (reg:s.mem r=x)
    (trace:BEval R (.seq (.read r) body) (transcripts s (x::xs) []) n t):
    ∃m,1+m=n ∧ BEval R body (transcripts s xs []) m t:=by
  cases trace with
  | seq first rest =>
    cases first with
    | read eq bd =>
      change _ :: _ = _ :: _ at eq
      obtain ⟨rfl,rfl⟩:=List.cons.inj eq
      refine ⟨_,rfl,?_⟩
      simpa [transcripts,NatState.put,←reg] using rest
theorem solution :
    ∃ B:ℕ,∀ (pts:Points) (active:Set ℕ) (a b c d base bank buf σ:ℕ) (s:NatState),
      active ⊆ {j | j<pts.length} → AnchorPlaneOperations.Ready base bank s pts active →
      BoundedWords (pointWords pts) σ → BoundedWords (RROp.report a b c d).words σ →
      base<cap σ → bank<cap σ → buf<cap σ → bank≠buf → bank+1≠buf →
      s.mem 59=base → s.mem 58=bank → s.mem 60=buf → s.mem 51=a → s.mem 52=b → s.mem 53=c → s.mem 54=d →
      ∃ (out:List ℕ) (n:ℕ) (v:NatState),BEval (cap σ) AnchorReportBuffer.query s n v ∧
        n  ≤  B*((H pts.length)^2+out.length) ∧ out.Nodup ∧ (∀i,i∈out ↔ i∈inRect pts active a b c d) ∧
        Saved base buf v out ∧ v.mem 62=0 ∧ v.mem 59=base ∧ v.mem 58=bank ∧ v.mem 60=buf ∧
        AnchorPlaneOperations.Ready base bank v pts active ∧ v.input=s.input ∧ v.output=s.output ∧
        (∀i,Unwritten base buf out.length i → v.mem i=s.mem i) ∧
        ∀ (w pc:ℕ) (st:Config w) (P:Program) (ω:ℕ→BitVec w),
          (8*(AnchorReportBuffer.query.degree+1))*Nat.clog 2 (σ+3)  ≤  w → st.pc=pc →
          At P pc (AnchorReportBuffer.query.emit.code pc) → Matches s (view st) →
          ∃ j,j  ≤  (AnchorReportBuffer.query.emit.size+2)*n ∧ (run P ω st j).pc=pc+AnchorReportBuffer.query.emit.size ∧
            Matches v (view (run P ω st j)) ∧ (∀i<j,¬IsCompleted P (run P ω st i)) ∧
            ∀i  ≤  j,(run P ω st i).coinPos=st.coinPos ∧ usedCells (run P ω st i)  ≤  usedCells st+i := by
  obtain ⟨Q,spec⟩:=report_bounded_trace
  refine ⟨6*Q+2,?_⟩
  intro pts active a b c d base bank buf σ s range ready hw bounds bb bk bf ne side baseReg bankReg selector ra rb rc rd
  let src:=localState base bank s
  let tmp:=transcripts src [a,b,c,d] []
  obtain ⟨n,t,lo,hi,run_,_,rep,hiBound,xcut,counts,time⟩:=spec pts active a b c d σ tmp range hw bounds rfl ready.1
  change ∀i,t.output.count i=catalogHits pts active (cover (H pts.length) 0 lo hi) c d i at counts
  change n  ≤  Q*(((cover (H pts.length) 0 lo hi).length+1)*H pts.length+t.output.length) at time
  obtain ⟨nodes,nd,mem,len⟩:=rankReport pts active a b c d lo hi t.output hiBound xcut counts
  obtain ⟨n1,e1,h1⟩:=unRead (dropReads 1 reportCmd) src t [b,c,d] (r:=51) ra run_
  obtain ⟨n2,e2,h2⟩:=unRead (dropReads 2 reportCmd) src t [c,d] (r:=52) rb h1
  obtain ⟨n3,e3,h3⟩:=unRead (dropReads 3 reportCmd) src t [d] (r:=53) rc h2
  obtain ⟨m,e4,h4⟩:=unRead body src t [] (r:=54) rd h3
  have large:128<cap σ ∧ σ+1<cap σ:=by
    unfold cap
    have low:=Nat.pow_le_pow_left (by omega : 3 ≤ σ+3) 8
    have hi:=Nat.pow_le_pow_right (by omega : 0<σ+3) (by decide : 1 ≤ 8)
    simp only [pow_one] at hi;omega
  have size:=hw pts.length (by simp [pointWords])
  let z:=s.put 61 0
  have zlow (i:ℕ) (le:i ≤ 60):z.mem i=s.mem i:=by simp [z,NatState.put,Function.update_of_ne (by omega : i≠61)]
  have zhigh (i:ℕ) (hi:128 ≤ i):z.mem i=s.mem i:=by simp [z,NatState.put,Function.update_of_ne (by omega : i≠61)]
  have img:=extract baseReg bankReg
  have ctx:Stored base bank buf s.input s.output (transcripts src [] []) z:=by
    refine ⟨⟨rfl,rfl,(zlow _ (by decide)).trans baseReg,(zlow _ (by decide)).trans bankReg,
      fun i h=>(zlow i (by omega)).trans (img.reg i h),fun i h=>(zhigh _ (high ..)).trans (img.heap i h)⟩,
      (zlow _ le_rfl).trans selector,by simp [z,NatState.put,transcripts],by simp [transcripts]⟩
  obtain ⟨k,u,steps,kt,done_,frame⟩:=collecting bb bk bf ne large.1 h4 (by decide) (by decide) (by omega) z ctx
  let v:=u.put 62 0
  have vkeep (i:ℕ) (ne:i≠62):v.mem i=u.mem i:=by simp [v,NatState.put,Function.update_of_ne ne]
  have vlow (i:ℕ) (le:i ≤ 61):v.mem i=u.mem i:=vkeep _ (by omega)
  have vhigh (i:ℕ) (hi:128 ≤ i):v.mem i=u.mem i:=vkeep _ (by omega)
  have tr:BEval (cap σ) AnchorReportBuffer.query s (1+(k+1)) v:=
    .seq (.set (by change 0<cap σ;omega)) (.seq steps (.set (by change 0<cap σ;omega)))
  have after:Image base bank (transcripts t s.input s.output) v:=⟨done_.img.input,done_.img.output,
    (vlow _ (by decide)).trans done_.img.baseReg,(vlow _ (by decide)).trans done_.img.bankReg,
    fun i h=>(vlow i (by omega)).trans (done_.img.reg i h),fun i h=>(vhigh _ (high ..)).trans (done_.img.heap i h)⟩
  have saved:Saved base buf v t.output:=⟨(vlow _ le_rfl).trans done_.saved.1,
    fun j i h=>(vhigh _ (high ..)).trans (done_.saved.2 j i h)⟩
  have unchanged (i:ℕ) (h:Unwritten base buf t.output.length i):v.mem i=s.mem i:=(vhigh _ h.1).trans ((frame i h).trans (zhigh i h.1))
  have ids:IDs base bank v.mem pts:=by
    intro i hi
    apply Eq.trans _ (ready.2 i hi)
    apply unchanged
    exact ⟨high ..,fun j _=>by simp [identifier,bufferSlot,cell,Nat.pair_eq_pair,side]⟩
  have pos:1  ≤  H pts.length:=by unfold H;omega
  have radius:((cover (H pts.length) 0 lo hi).length+1)*H pts.length  ≤  3*(H pts.length)^2:=by
    calc
      _  ≤  (2*H pts.length+1)*H pts.length:=Nat.mul_le_mul_right _ (by omega)
      _  ≤  _:=by nlinarith [Nat.mul_le_mul_left (H pts.length) pos]
  have nbound:=time.trans (Nat.mul_le_mul_left Q (Nat.add_le_add_right radius _))
  have cost:1+(k+1)  ≤  (6*Q+2)*((H pts.length)^2+t.output.length):=by
    have one:(1:ℕ)  ≤  (H pts.length)^2:=by simpa using Nat.pow_le_pow_left pos 2
    nlinarith [Nat.zero_le (Q*t.output.length)]
  refine ⟨t.output,_,v,tr,cost,nd,mem,saved,by simp [v,NatState.put],after.baseReg,after.bankReg,
    (vlow _ (by decide)).trans done_.buffer,⟨liftLayout after rep,ids⟩,after.input,after.output,unchanged,?_⟩
  intro w pc st P ω wide entry code start
  obtain ⟨j,time,pc',state,inside,peak⟩:=native_command_link _ (by decide : AnchorReportBuffer.query.room) σ w wide s v _ tr P ω pc st entry code start
  exact ⟨j,time,pc',state,fun i hi=>(inside i hi).2.2,peak⟩
