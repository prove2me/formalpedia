-- Prove2me | solution 1 for DynApproxIdx.Main.native_allocate_errata_payload_slab
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:40:42.362577+00:00
-- url     : https://prove2.me/submissions/01ddb636-aa45-4612-9706-250e13549d3a

import Definitions.hex_5e.hex_d7.Def_DynApproxIdx_Main_NativeErrataAllocatePayload

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataAllocatePayload DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeErrataPayloadInvoke (Header)
set_option maxHeartbeats 1500000

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop := e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩
private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2
private theorem addVal {R s e f a b} (u : val R s e a) (v : val R s f b) : val R s (e+f) (a+b) := by
  refine ⟨?_,u.2,v.2⟩
  change e.eval s.mem+f.eval s.mem=_
  rw [u.1,v.1]
private theorem mulVal {R s e f a b} (u : val R s e a) (v : val R s f b) : val R s (e*f) (a*b) := by
  refine ⟨?_,u.2,v.2⟩
  change e.eval s.mem*f.eval s.mem=_
  rw [u.1,v.1]

private theorem literal {R k : ℕ} (s : NatState) (p : k < R) : val R s (Expr.lit k) k := ⟨rfl,p⟩

private theorem storeValue {R addr arg s index value} (a : val R s addr index) (b : val R s arg value)
    (low : 128 ≤ index) : BEval R (.store addr arg) s 1 (s.put index value) := by
  rw [←a.1,←b.1]
  exact .store a.2 (Or.inr (a.1 ▸ low)) b.2

private theorem addressVal {R frame k : ℕ} (u : NatState) (pr : u.mem 63=frame) (room : frame+k < R) :
    val R u (NativeErrataCallFrame.address k) (frame+k) := by
  exact addVal (regVal u 63 _ (by decide) pr (by omega)) (literal u (by omega : k < R))

private theorem fetch {R frame k word : ℕ} (u : NatState) (lo : 128 ≤ frame) (pr : u.mem 63=frame)
    (room : frame+k < R) (state : u.mem (frame+k)=word) (fit : word < R) : val R u (take k) word := by
  have atAddr:=addressVal u pr room
  refine ⟨(congrArg u.mem atAddr.1).trans state,atAddr.2,?_,?_⟩
  · rw [atAddr.1]
    exact Or.inr (by omega)
  · rwa [atAddr.1,state]

theorem solution : NativeErrataAllocatePayload.Spec := by
  constructor
  · intro R frame start n h s low room region alloc strideFit base count cursor hWords
    let size:=3*n
    let lp:=links start n
    let vp:=vectors start n
    let e:=limit start n h.stride
    have EqL : start+4*size=lp := by simp [size,lp,links];omega
    have EqV : lp+size=vp := by simp [lp,vp,size,links,vectors];omega
    have EqE : vp+size*h.stride=e := rfl
    have allHi : start ≤ lp ∧ lp ≤ vp ∧ vp ≤ e ∧ e < R := by
      refine ⟨?_,?_,?_,alloc⟩ <;> omega
    have sizeFit : size < R := by unfold size at EqL ⊢;omega
    have strideAt : s.mem (frame+19)=h.stride := hWords 7 (by change 7 < 9;decide)
    let a:=s.put 60 start
    let b:=a.put 54 h.stride
    let c:=b.put 55 size
    let d:=c.put 53 lp
    let f:=d.put 56 vp
    have one : BEval R (.set 60 (take 52)) s 1 a :=
      putValue (fetch s low base (by omega) cursor (by omega))
    have baseA : a.mem 63=frame := by simpa [a,NatState.put] using base
    have strideA : a.mem (frame+19)=h.stride := by
      simpa [a,NatState.put,Function.update_of_ne (by omega : frame+19≠60)] using strideAt
    have two : BEval R (.set 54 (take 19)) a 1 b :=
      putValue (fetch a low baseA (by omega) strideA strideFit)
    have nB : b.mem 9=n := by simpa [b,a,NatState.put] using count
    have three : BEval R (.set 55 (3*reg 9)) b 1 c := putValue
      (mulVal (⟨rfl,by change 3 < R;omega⟩ : val R b 3 3) (regVal b 9 _ (by decide) nB (by unfold size at sizeFit;omega)))
    have c60 : c.mem 60=start := by simp [c,b,a,NatState.put]
    have c55 : c.mem 55=size := by simp [c,NatState.put]
    have four : BEval R (.set 53 (reg 60+4*reg 55)) c 1 d := putValue
      (EqL ▸ addVal (regVal c 60 _ (by decide) c60 (by omega))
        (mulVal (⟨rfl,by change 4 < R;omega⟩ : val R c 4 4) (regVal c 55 _ (by decide) c55 sizeFit)))
    have five : BEval R (.set 56 (reg 53+reg 55)) d 1 f := putValue
      (EqV ▸ addVal (regVal d 53 _ (by decide) (by simp [d,NatState.put]) (by omega))
        (regVal d 55 _ (by decide) (by simpa [d,NatState.put] using c55) sizeFit))
    have fHeld (j : ℕ) (no : j∉scratch) : f.mem j=s.mem j := by
      have off : j≠53 ∧ j≠54 ∧ j≠55 ∧ j≠56 ∧ j≠60 := by simpa [scratch] using no
      simp [f,d,c,b,a,NatState.put,Function.update_of_ne off.1,Function.update_of_ne off.2.1,Function.update_of_ne off.2.2.1,
        Function.update_of_ne off.2.2.2.1,Function.update_of_ne off.2.2.2.2]
    have f63 : f.mem 63=frame := (fHeld _ (by decide)).trans base
    have f60 : f.mem 60=start := by simp [f,d,c,b,a,NatState.put]
    have f53 : f.mem 53=lp := by simp [f,d,NatState.put]
    have f56 : f.mem 56=vp := by simp [f,NatState.put]
    have f55 : f.mem 55=size := by simp [f,d,c,NatState.put]
    have f54 : f.mem 54=h.stride := by simp [f,d,c,b,NatState.put]
    let x:=f.put (frame+16) start
    let y:=x.put (frame+17) lp
    let z:=y.put (frame+18) vp
    let q:=z.put (frame+20) 0
    let out:=q.put (frame+52) e
    have keep16 (j : ℕ) (ne : j≠frame+16) : x.mem j=f.mem j := by simp [x,NatState.put,Function.update_of_ne ne]
    have keep17 (j : ℕ) (ne : j≠frame+17) : y.mem j=x.mem j := by simp [y,NatState.put,Function.update_of_ne ne]
    have keep18 (j : ℕ) (ne : j≠frame+18) : z.mem j=y.mem j := by simp [z,NatState.put,Function.update_of_ne ne]
    have keep20 (j : ℕ) (ne : j≠frame+20) : q.mem j=z.mem j := by simp [q,NatState.put,Function.update_of_ne ne]
    have keep52 (j : ℕ) (ne : j≠frame+52) : out.mem j=q.mem j := by simp [out,NatState.put,Function.update_of_ne ne]
    have park (j : ℕ) (lo : j < 128) : y.mem j=f.mem j :=
      (keep17 j (by omega)).trans (keep16 j (by omega))
    have parkZ (j : ℕ) (lo : j < 128) : z.mem j=f.mem j := (keep18 j (by omega)).trans (park j lo)
    have parkQ (j : ℕ) (lo : j < 128) : q.mem j=f.mem j := (keep20 j (by omega)).trans (parkZ j lo)
    have six : BEval R (NativeErrataAllocatePayload.put 16 (reg 60)) f 1 x :=
      storeValue (addressVal f f63 (by omega : frame+16 < R)) (regVal f 60 _ (by decide) f60 (by omega)) (by omega)
    have seven : BEval R (NativeErrataAllocatePayload.put 17 (reg 53)) x 1 y :=
      storeValue (addressVal x ((keep16 _ (by omega)).trans f63) (by omega : frame+17 < R))
        (regVal x 53 _ (by decide) ((keep16 _ (by omega)).trans f53) (by omega)) (by omega)
    have eight : BEval R (NativeErrataAllocatePayload.put 18 (reg 56)) y 1 z :=
      storeValue (addressVal y ((park 63 (by decide)).trans f63) (by omega : frame+18 < R))
        (regVal y 56 _ (by decide) ((park 56 (by decide)).trans f56) (by omega)) (by omega)
    have nine : BEval R (NativeErrataAllocatePayload.put 20 0) z 1 q :=
      storeValue (addressVal z ((parkZ 63 (by decide)).trans f63) (by omega : frame+20 < R))
        (literal z (by omega : 0 < R)) (by omega)
    have ten : BEval R (NativeErrataAllocatePayload.put 52 (reg 56+reg 55*reg 54)) q 1 out :=
      storeValue (addressVal q ((parkQ 63 (by decide)).trans f63) (by omega : frame+52 < R))
        (EqE ▸ addVal (regVal q 56 _ (by decide) ((parkQ 56 (by decide)).trans f56) (by omega))
          (mulVal (regVal q 55 _ (by decide) ((parkQ 55 (by decide)).trans f55) sizeFit)
            (regVal q 54 _ (by decide) ((parkQ 54 (by decide)).trans f54) strideFit))) (by omega)
    have exec : BEval R program s 10 out := .seq one (.seq two (.seq three (.seq four (.seq five
      (.seq six (.seq seven (.seq eight (.seq nine (.seq ten (.skip _))))))))))
    have final (j : ℕ) (no : j∉scratch) (a : j≠frame+16) (b : j≠frame+17) (c : j≠frame+18)
        (d : j≠frame+20) (e : j≠frame+52) : out.mem j=s.mem j :=
      (keep52 j e).trans ((keep20 j d).trans ((keep18 j c).trans ((keep17 j b).trans ((keep16 j a).trans (fHeld j no)))))
    refine ⟨out,exec,?_,by simp [out,NatState.put,e],
      (final 63 (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)).trans base,
      (final 9 (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)).trans count,rfl,rfl,final⟩
    intro j jb
    change j < 9 at jb
    by_cases changed : j=4 ∨ j=5 ∨ j=6 ∨ j=8
    · rcases changed with rfl | rfl | rfl | rfl <;>
        simp [out,q,z,y,x,NatState.put,Allocated,Header.words,rows,lp,vp,Nat.add_assoc,
          Function.update_of_ne (by omega : frame+16≠frame+52),Function.update_of_ne (by omega : frame+17≠frame+52),
          Function.update_of_ne (by omega : frame+18≠frame+52),Function.update_of_ne (by omega : frame+20≠frame+52),
          Function.update_of_ne (by omega : frame+16≠frame+20),Function.update_of_ne (by omega : frame+17≠frame+20),
          Function.update_of_ne (by omega : frame+18≠frame+20),Function.update_of_ne (by omega : frame+16≠frame+18),
          Function.update_of_ne (by omega : frame+17≠frame+18),Function.update_of_ne (by omega : frame+16≠frame+17)]
    · have stay : out.mem (frame+12+j)=s.mem (frame+12+j) := final _
        (by simp [scratch];omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [stay,hWords j jb]
      interval_cases j <;> simp [Allocated,Header.words] at changed ⊢
  · dsimp [program,cmds,take,NativeErrataAllocatePayload.put,NativeErrataCallFrame.address,Cmd.room,Expr.need]
    decide
