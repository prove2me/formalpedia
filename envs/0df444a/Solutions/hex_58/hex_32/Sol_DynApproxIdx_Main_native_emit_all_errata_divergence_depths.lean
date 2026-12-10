-- Prove2me | solution 1 for DynApproxIdx.Main.native_emit_all_errata_divergence_depths
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:50:00.809717+00:00
-- url     : https://prove2.me/submissions/858751b2-7e8f-45c7-b653-64db36f76ef6

import Definitions.hex_af.hex_7a.Def_DynApproxIdx_Main_NativeErrataDepthTags
import Theorems.hex_fd.hex_e6.Thm_DynApproxIdx_Main_native_emit_errata_divergence_depth

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataDepthTags DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeRopePrefix (value slot)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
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



private theorem scan {back σ g h q table dest ref len pieces depth parts name inv x ys I root}
    (ready : Input back σ g h q table dest ref len pieces depth parts name inv x ys I root)
    (fuel i : ℕ) (s : NatState) (iv : I s) (left : i+fuel=ys.length) (cursor : s.mem 62=i)
    (written : ∀j,j < i → s.mem (dest+j)=(ys.map (NativeErrataDepthTag.tag back x len))[j]!) :
    ∃ (cost : ℕ) (d : NatState),cost ≤ 1+(26+(pieces+4)*parts)*fuel ∧ BEval (cap σ) (loop back) s cost d ∧
      wordsAt d.mem dest (ys.map (NativeErrataDepthTag.tag back x len)) ∧ I d ∧ d.mem 62=ys.length ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,Held g h q dest ys.length j → d.mem j=s.mem j := by
  let R:=cap σ
  have maxR:=ready.sizeFit
  have low:=ready.low
  have room:=ready.room
  induction fuel generalizing i s with
  | zero =>
    have here : i=ys.length := by omega
    obtain ⟨base,sz⟩:=ready.config s iv
    have right := stored (R:=R) s 25 ys.length base low (by omega) sz maxR
    have valueI := regVal (R:=R) s 62 i (by decide) cursor (by omega)
    have run : BEval R (loop back) s 1 s := .stop ⟨valueI.2,right.2⟩ (by rw [valueI.1,right.1,here])
    exact ⟨1,s,by simp,run,by simpa [here,wordsAt] using written,iv,cursor.trans here,rfl,rfl,fun _ _=>rfl⟩
  | succ f ih =>
    have live : i<ys.length := by omega
    obtain ⟨base,sz⟩:=ready.config s iv
    have right := stored (R:=R) s 25 ys.length base low (by omega) sz maxR
    have valueI := regVal (R:=R) s 62 i (by decide) cursor (by omega)
    let y:=ys[i]
    have atY : ys[i]?=some y := List.getElem?_eq_getElem live
    obtain ⟨model,partsBound⟩:=ready.decode s iv i y atY cursor
    obtain ⟨k,u,kb,body,tag,ip,ot,preserve⟩:=native_emit_errata_divergence_depth.1
      back σ g h q table dest ref i len pieces depth name inv x y s model
    have next : u.mem 62=i := (preserve _ ⟨model.kept _ (by simp),(by simp [NativeLexCatalogOrder.writes];omega),
      by decide,by decide,by have := ready.destLow;omega⟩).trans cursor
    let v:=u.put 62 (i+1)
    have inc : BEval R (incr 62) u 1 v := by
      apply putValue
      refine ⟨?_,(regVal (R:=R) u 62 i (by decide) next (by omega)).2,by change 1<R;omega⟩
      change u.mem 62+1=i+1
      rw [next]
    have frame (j : ℕ) (hj : Held g h q dest ys.length j) : v.mem j=s.mem j := by
      obtain ⟨save,extra,a,b,c,range⟩:=hj
      have neq : j≠dest+i := by omega
      exact (Function.update_of_ne c _ _).trans (preserve j ⟨save,extra,a,b,neq⟩)
    have written' : ∀ j,j < i+1 → v.mem (dest+j)=(ys.map (NativeErrataDepthTag.tag back x len))[j]! := by
      intro j inside
      have large:=ready.destLow
      have noReg : dest+j≠62 := by omega
      have heap : v.mem (dest+j)=u.mem (dest+j) := Function.update_of_ne noReg _ _
      by_cases last : j=i
      · subst j
        have lenFit : i < (ys.map (NativeErrataDepthTag.tag back x len)).length := by simpa using live
        have word : (ys.map (NativeErrataDepthTag.tag back x len))[i]! = NativeErrataDepthTag.tag back x len y := by
          rw [getElem!_pos (ys.map (NativeErrataDepthTag.tag back x len)) i lenFit]
          simp [y]
        rw [heap,tag,word]
      · obtain ⟨safe,extra⟩:=ready.tagPreserved j (by omega)
        exact heap.trans ((preserve _ ⟨safe,extra,by omega,by omega,by omega⟩).trans (written j (by omega)))
    obtain ⟨n,d,nb,tail,out,di,last,fin,final,kept⟩:=ih (i+1) v (ready.stable s v iv frame) (by omega)
      (by simp [v,NatState.put]) written'
    have one : BEval R (iteration back) s (k+1) v := .seq body inc
    have search : BEval R (loop back) s (1+(k+1)+n) d := .more ⟨valueI.2,right.2⟩
      (by rw [valueI.1,right.1];exact live) one tail
    have charge:=Nat.mul_le_mul_left (pieces+4) partsBound
    refine ⟨1+(k+1)+n,d,?_,search,out,di,last,fin.trans ip,final.trans ot,fun j h=>(kept j h).trans (frame j h)⟩
    rw [Nat.mul_succ]
    omega

theorem solution : NativeErrataDepthTags.Spec := by
  constructor
  · intro back σ g h q table dest ref len pieces depth parts name inv x ys I s ready
    let u:=s.put 62 0
    have start : BEval (cap σ) (.set 62 0) s 1 u := .set (by change 0<cap σ;have := ready.room;omega)
    have frame (j : ℕ) (hold : Held g h q dest ys.length j) : u.mem j=s.mem j := by
      exact Function.update_of_ne hold.2.2.2.2.1 _ _
    obtain ⟨n,d,nb,run,out,id,idx,ip,ot,keep⟩:=scan ready ys.length 0 u (ready.stable s u ready.core frame)
      (by omega) (by simp [u,NatState.put]) (by omega)
    exact ⟨1+n,d,by unfold work;omega,.seq start run,out,id,idx,ip,ot,fun j h=>(keep j h).trans (frame j h)⟩
  · intro back
    have one := native_emit_errata_divergence_depth.2 back
    repeat' first | exact one | apply And.intro | exact True.intro | decide
