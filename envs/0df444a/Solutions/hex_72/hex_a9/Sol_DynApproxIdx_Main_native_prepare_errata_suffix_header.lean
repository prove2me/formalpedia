-- Prove2me | solution 1 for DynApproxIdx.Main.native_prepare_errata_suffix_header
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:56:11.861402+00:00
-- url     : https://prove2.me/submissions/a7e2cdde-0b75-46f2-8aa9-b785fc807052

import Definitions.hex_0b.hex_72.Def_DynApproxIdx_Main_NativeErrataSuffixHeader
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataSuffixHeader DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)

private theorem copyCell {R frame src dst v : ℕ} (s : NatState)
    (floor : 128 ≤ frame) (srcBound : frame+src<R) (dstBound : frame+dst<R)
    (ptr : s.mem 63=frame) (stored : s.mem (frame+src)=v) (small : v<R) :
    ∃ u,BEval R (copy src dst) s 1 u ∧ u.mem (frame+dst)=v ∧ u.mem 63=frame ∧
      u.input=s.input ∧ u.output=s.output ∧ ∀j,j≠frame+dst → u.mem j=s.mem j := by
  let addr:=NativeErrataCallFrame.address
  let u:=s.put (frame+dst) v
  have addrEq (k : ℕ) : (addr k).eval s.mem=frame+k := by
    change s.mem 63+k=_
    rw [ptr]
  have addrSmall (k : ℕ) (fit : frame+k<R) : (addr k).small R s.mem := by
    exact ⟨⟨Or.inl (by decide),ptr.symm ▸ (by omega : frame<R)⟩,by change k<R;omega⟩
  have low : 128 ≤ (addr dst).eval s.mem := by rw [addrEq];omega
  have expr : (Expr.load (addr src)).small R s.mem := by
    refine ⟨addrSmall src srcBound,?_⟩
    rw [addrEq,stored]
    exact ⟨Or.inr (by omega),small⟩
  have save : BEval R (copy src dst) s 1 u := by
    have hz : (Expr.load (addr src)).eval s.mem=v := by
      change s.mem ((addr src).eval s.mem)=_
      rw [addrEq,stored]
    change BEval R (.store (addr dst) (.load (addr src))) s 1 (s.put (frame+dst) v)
    rw [←addrEq dst,←hz]
    exact .store (addrSmall dst dstBound) (Or.inr low) expr
  have unchanged (j : ℕ) (ne : j≠frame+dst) : u.mem j=s.mem j := by simp [u,NatState.put,Function.update_of_ne ne]
  exact ⟨u,save,by simp [u,NatState.put],(unchanged 63 (by omega)).trans ptr,rfl,rfl,unchanged⟩

theorem solution : NativeErrataSuffixHeader.Spec := by
  constructor
  · intro R frame g n links s low fit gFit nFit ptrFit ptr savedG savedN savedLinks
    obtain ⟨u,first,gAt,u63,ui,uo,heapU⟩:=copyCell (R:=R) (src:=39) (dst:=32) s low (by omega) (by omega) ptr savedG gFit
    have nAt := (heapU 9 (by omega)).trans savedN
    have bounds (j : ℕ) (h : j∈([9] : List ℕ)) : j < 63 ∧ u.mem j < R := by
      simp at h
      subst j
      exact ⟨by decide,nAt.symm ▸ nFit⟩
    obtain ⟨v,second,writeN,v63,vi,vo,heapV⟩:=native_save_and_restore_errata_call_frame.1 R frame 34 [9] u
      low (by simpa using show frame+34+1<R by omega) u63 bounds
    have linkAt : v.mem (frame+17)=links := (heapV _ (Or.inl (by omega))).trans ((heapU _ (by omega)).trans savedLinks)
    have countAt : v.mem (frame+34)=n := by simpa [nAt] using writeN 0 (by simp)
    obtain ⟨d,third,dLink,d63,di,doo,heapD⟩:=copyCell (R:=R) (src:=17) (dst:=41) v low (by omega) (by omega) v63 linkAt ptrFit
    refine ⟨d,.seq first (.seq second third),d63,(heapD _ (by omega)).trans ((heapV _ (Or.inl (by omega))).trans gAt),
      (heapD _ (by omega)).trans countAt,dLink,di.trans (vi.trans ui),doo.trans (vo.trans uo),?_⟩
    intro j off
    exact (heapD _ off.2.2).trans ((heapV _ (by simp only [List.length_cons,List.length_nil];have := off.2.1;omega)).trans (heapU _ off.1))
  · have one := (native_save_and_restore_errata_call_frame.2.2 34 [9] (by intro j b;simp at b;omega)).1
    refine ⟨?_,one,?_⟩ <;> (dsimp [copy,NativeErrataCallFrame.address,Cmd.room,Expr.need];decide)
