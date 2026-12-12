-- Prove2me | solution 1 for DynApproxIdx.Main.native_relay_prepared_windows
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T05:20:41.454837+00:00
-- url     : https://prove2.me/submissions/d96923d6-8401-41ae-b90e-758d549978bf

import Definitions.hex_e4.hex_24.Def_DynApproxIdx_Main_NativeRelayPreparedWindows

open DynApproxIdx.Main NativeRelayPreparedWindows NativeNumericFormation
open RangeTree.RAM

private theorem copyCall {R src dst : ℕ} {xs : List ℕ} {s : NatState}
    (srcLo : 128 ≤ src) (dstLo : 128 ≤ dst)
    (srcHi : src + xs.length < R) (dstHi : dst + xs.length < R)
    (sep : src + xs.length ≤ dst ∨ dst + xs.length ≤ src)
    (data : wordsAt s.mem src xs) (values : ∀p∈xs,p < R) :
    ∃ d, BEval R (NativeRelayPreparedWindows.bindCopy src xs.length dst) s (3*xs.length+5) d ∧
      wordsAt d.mem dst xs ∧ wordsAt d.mem src xs ∧
      (∀j,128≤j → j≠62 → (j<dst ∨ dst+xs.length≤j) → d.mem j=s.mem j) ∧
      d.input=s.input ∧ d.output=s.output := by
  let a:=s.put 8 src
  let b:=a.put 9 xs.length
  let c:=b.put 60 dst
  have set8 : BEval R (.set 8 (.lit src)) s 1 a := by
    exact .set (by change src<R; omega)
  have set9 : BEval R (.set 9 (.lit xs.length)) a 1 b := by
    exact .set (by change xs.length<R; omega)
  have set60 : BEval R (.set 60 (.lit dst)) b 1 c := by
    exact .set (by change dst<R; omega)
  have c8 : c.mem 8=src := by simp [c,b,a,NatState.put]
  have c9 : c.mem 9=xs.length := by simp [c,b,a,NatState.put]
  have c60 : c.mem 60=dst := by simp [c,b,a,NatState.put]
  have keepSrc (j : ℕ) (lo : 128≤j) : c.mem j=s.mem j := by
    have h60 : j≠60 := by omega
    have h9 : j≠9 := by omega
    have h8 : j≠8 := by omega
    calc
      c.mem j = b.mem j := by simp [c,NatState.put,Function.update_of_ne h60]
      _ = a.mem j := by simp [b,NatState.put,Function.update_of_ne h9]
      _ = s.mem j := by simp [a,NatState.put,Function.update_of_ne h8]
  have cData : wordsAt c.mem src xs := by
    intro i hi
    rw [keepSrc (src+i) (by omega)]
    exact data i hi
  obtain ⟨d,run,dstData,srcData,_,din,dout,frame⟩ :=
    native_copy_catalog_references.1 R src dst xs c srcLo dstLo srcHi dstHi sep
      c8 c9 c60 cData values
  refine ⟨d, ?_, dstData, srcData, ?_, ?_, ?_⟩
  · have h : BEval R _ s (1+(1+(1+(3*xs.length+2)))) d :=
      .seq set8 (.seq set9 (.seq set60 run))
    have cost : 1+(1+(1+(3*xs.length+2)))=3*xs.length+5 := by omega
    rw [← cost]
    exact h
  · intro j lo ne outside
    have highFrame := frame j ne outside
    have setFrame : c.mem j=s.mem j := keepSrc j lo
    exact highFrame.trans setFrame
  · exact din.trans rfl
  · exact dout.trans rfl

theorem solution : NativeRelayPreparedWindows.Spec := by
  intro R src₁ dst₁ src₂ dst₂ xs ys s src₁Lo dst₁Lo src₂Lo dst₂Lo
    src₁Hi dst₁Hi src₂Hi dst₂Hi sep₁ sep₂ dstSep dst₁Src₂ dst₂Src₁
    xsAt ysAt xsFit ysFit
  obtain ⟨u,first,xsDst,xsSrc,frame₁,ui,uo⟩ :=
    copyCall src₁Lo dst₁Lo src₁Hi dst₁Hi sep₁ xsAt xsFit
  have ysAtU : wordsAt u.mem src₂ ys := by
    intro i hi
    have preserved := frame₁ (src₂+i) (by omega) (by omega) (by
      rcases dst₁Src₂ with h|h
      · right; omega
      · left; omega)
    exact preserved.trans (ysAt i hi)
  obtain ⟨d,second,ysDst,ysSrc,frame₂,di,doo⟩ :=
    copyCall src₂Lo dst₂Lo src₂Hi dst₂Hi sep₂ ysAtU ysFit
  have xsDstFinal : wordsAt d.mem dst₁ xs := by
    intro i hi
    have preserved := frame₂ (dst₁+i) (by omega) (by omega) (by
      rcases dstSep with h|h
      · left; omega
      · right; omega)
    exact preserved.trans (xsDst i hi)
  have xsSrcFinal : wordsAt d.mem src₁ xs := by
    intro i hi
    have preserved := frame₂ (src₁+i) (by omega) (by omega) (by
      rcases dst₂Src₁ with h|h
      · right; omega
      · left; omega)
    exact preserved.trans (xsSrc i hi)
  refine ⟨d, ?_, xsDstFinal, ysDst, xsSrcFinal, ysSrc, ?_, ?_⟩
  · have run : BEval R _ s (3*xs.length+5+(3*ys.length+5)) d := .seq first second
    have cost : 3*xs.length+5+(3*ys.length+5)=3*(xs.length+ys.length)+10 := by omega
    rw [← cost]
    exact run
  · exact di.trans ui
  · exact doo.trans uo
