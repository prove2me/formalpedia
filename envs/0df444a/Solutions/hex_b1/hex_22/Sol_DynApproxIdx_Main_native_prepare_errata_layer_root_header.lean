-- Prove2me | solution 1 for DynApproxIdx.Main.native_prepare_errata_layer_root_header
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:53:59.769799+00:00
-- url     : https://prove2.me/submissions/9efef470-423f-4e67-a362-2d997bdd42d7

import Definitions.hex_a1.hex_97.Def_DynApproxIdx_Main_NativeErrataLayerRootHeader
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataLayerRootHeader DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeErrataSortTaskHeader (switch recover)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeSortAndInstallTerminal (Parameters)
set_option maxHeartbeats 1500000

private theorem restoreControls {R frame k : ℕ} {rs xs : List ℕ} {s : NatState}
    (space : 128 ≤ frame) (fit : frame+k+rs.length < R) (base : s.mem 63=frame)
    (eq : xs.length=rs.length) (nd : rs.Nodup) (range : ∀ r∈rs,r < 63) (values : ∀ x∈xs,x < R)
    (stored : wordsAt s.mem (frame+k) xs) :
    ∃ d,BEval R (NativeErrataCallFrame.restore k rs) s rs.length d ∧
      rs.map d.mem=xs ∧ d.mem 63=frame ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀ j,j∉rs → d.mem j=s.mem j) := by
  obtain ⟨d,run,valuesD,baseD,ip,ot,preserve⟩:=native_save_and_restore_errata_call_frame.2.1 R frame k rs xs s
    space fit base eq nd range values stored
  refine ⟨d,run,?_,baseD,ip,ot,?_⟩
  · apply List.ext_getElem?
    intro i
    by_cases inRange : i < rs.length
    · have h : i < xs.length := by omega
      rw [List.getElem?_map,List.getElem?_eq_getElem inRange,List.getElem?_eq_getElem h]
      exact congrArg some (valuesD i rs[i] xs[i] (List.getElem?_eq_getElem inRange) (List.getElem?_eq_getElem h))
    · have h : ¬ i < xs.length := by omega
      rw [List.getElem?_map,List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
      rfl
  · exact preserve

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop := e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩
private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2
private theorem switching {R frame g : ℕ} (u : NatState) (pr : u.mem 63=frame) (gov : u.mem 6=g)
    (frameFit : frame < R) (gFit : g < R) : ∃ d,BEval R switch u 2 d ∧ d.mem 63=g ∧ d.mem 62=frame ∧
      d.input=u.input ∧ d.output=u.output ∧ ∀ j,j≠62 → j≠63 → d.mem j=u.mem j := by
  let a:=u.put 62 frame
  let d:=a.put 63 g
  have one : BEval R (.set 62 (reg 63)) u 1 a := putValue (regVal u 63 _ (by decide) pr frameFit)
  have two : BEval R (.set 63 (reg 6)) a 1 d :=
    putValue (regVal a 6 _ (by decide) (by simpa [a,NatState.put] using gov) gFit)
  exact ⟨d,.seq one (.seq two (.skip _)),by simp [d,NatState.put],by simp [d,a,NatState.put],rfl,rfl,
    fun j aNe dNe=>by simp [d,a,NatState.put,Function.update_of_ne aNe,Function.update_of_ne dNe]⟩

private theorem returning {R frame : ℕ} (u : NatState) (ptr : u.mem 62=frame) (fit : frame < R) :
    ∃ d,BEval R recover u 1 d ∧ d.mem 63=frame ∧ d.input=u.input ∧ d.output=u.output ∧
      ∀ j,j≠63 → d.mem j=u.mem j := by
  let d:=u.put 63 frame
  have run : BEval R recover u 1 d := putValue (regVal u 62 _ (by decide) ptr fit)
  exact ⟨d,run,by simp [d,NatState.put],rfl,rfl,fun _ no=>by simp [d,NatState.put,Function.update_of_ne no]⟩


private theorem saveValues {R frame k : ℕ} {rs xs : List ℕ} {s : NatState}
    (low : 128 ≤ frame) (fit : frame+k+rs.length<R) (ptr : s.mem 63=frame)
    (small : ∀j∈rs,j<63) (rdy : rs.map s.mem=xs) (vals : ∀j∈xs,j<R) :
    ∃ d,BEval R (NativeErrataCallFrame.save k rs) s rs.length d ∧ wordsAt d.mem (frame+k) xs ∧
      d.mem 63=frame ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j < frame+k ∨ frame+k+rs.length ≤ j → d.mem j=s.mem j := by
  have values (j : ℕ) (h : j∈rs) : j<63 ∧ s.mem j<R := ⟨small j h,vals _ (rdy ▸ List.mem_map_of_mem h)⟩
  obtain ⟨d,run,stored,d63,di,doo,heap⟩:=native_save_and_restore_errata_call_frame.1 R frame k rs s low fit ptr values
  exact ⟨d,run,rdy ▸ stored,d63,di,doo,heap⟩

private theorem sources {R table n : ℕ} (u : NatState) (p51 : u.mem 51=table) (p52 : u.mem 52=n)
    (ptr : table < R) (size : n < R) :
    ∃ d,BEval R source u 2 d ∧ d.mem 8=table ∧ d.mem 9=n ∧ d.input=u.input ∧ d.output=u.output ∧
      ∀ j,j≠8 → j≠9 → d.mem j=u.mem j := by
  let a:=u.put 8 table
  let d:=a.put 9 n
  have p52A : a.mem 52=n := by simpa [a,NatState.put] using p52
  have first : BEval R (.set 8 (reg 51)) u 1 a := putValue (regVal u 51 _ (by decide) p51 ptr)
  have next : BEval R (.set 9 (reg 52)) a 1 d := putValue (regVal a 52 _ (by decide) p52A size)
  refine ⟨d,.seq first (.seq next (.skip _)),by simp [d,a,NatState.put],by simp [d,NatState.put],rfl,rfl,?_⟩
  intro j u v
  simp [d,a,NatState.put,Function.update_of_ne u,Function.update_of_ne v]

private theorem baseSmall (j : ℕ) (h : j∈baseRegisters) : j<63 := by simp [baseRegisters] at h;omega
private theorem stackSmall (j : ℕ) (h : j∈stackRegisters) : j<63 := by simp [stackRegisters] at h;omega
private theorem depthSmall (j : ℕ) (h : j∈depthRegisters) : j<63 := by simp [depthRegisters] at h;omega
private theorem sortSmall (j : ℕ) (h : j∈sortRegisters) : j<63 := by simp [sortRegisters] at h;omega

theorem solution : NativeErrataLayerRootHeader.Spec := by
  constructor
  · intro R frame g src dst table n base top s low fit disjoint gFit args fields p51 p52 cursor
    obtain ⟨p59,p61,p63⟩:=cursor
    have vars : src<R ∧ dst<R ∧ table<R ∧ n<R ∧ base<R ∧ top<R := by
      exact ⟨args _ (by simp),args _ (by simp),args _ (by simp),args _ (by simp),args _ (by simp),args _ (by simp)⟩
    obtain ⟨srcFit,dstFit,tableFit,nFit,baseFit,topFit⟩:=vars
    have gLow : 128 ≤ g := by omega
    obtain ⟨u,restore,got,u63,ui,uo,heapU⟩:=restoreControls
      (R:=R) (frame:=frame) (k:=96) (rs:=baseRegisters) (xs:=[g,src,dst]) low fit p63 rfl (by decide) baseSmall
      (by intro j h;simp at h;omega) fields
    have uData : u.mem 6=g ∧ u.mem 60=src ∧ u.mem 53=dst := by simpa [baseRegisters] using got
    have stackAt : stackRegisters.map u.mem=[base,top] := by
      simp [stackRegisters,(heapU 59 (by decide)).trans p59,(heapU 61 (by decide)).trans p61]
    obtain ⟨v,saveStack,stackStored,v63,vi,vo,heapV⟩:=saveValues
      (R:=R) (frame:=frame) (k:=30) low (by change frame+30+2<R;omega) u63 stackSmall stackAt (by intro j h;simp at h;omega)
    have v6 : v.mem 6=g := (heapV _ (Or.inl (by omega))).trans uData.1
    have v53 : v.mem 53=dst := (heapV _ (Or.inl (by omega))).trans uData.2.2
    have v52 : v.mem 52=n := (heapV _ (Or.inl (by omega))).trans ((heapU _ (by decide)).trans p52)
    have depthAt : depthRegisters.map v.mem=[g,dst,n] := by simp [depthRegisters,v6,v53,v52]
    obtain ⟨w,saveDepth,depthStored,w63,wi,wo,heapW⟩:=saveValues
      (R:=R) (frame:=frame) (k:=32) low (by change frame+32+3<R;omega) v63 depthSmall depthAt (by intro j h;simp at h;omega)
    have original (j : ℕ) (lo : j<frame+30) (active : j∉baseRegisters) : w.mem j=s.mem j :=
      (heapW _ (Or.inl (by omega))).trans ((heapV _ (Or.inl lo)).trans (heapU _ active))
    have w51 : w.mem 51=table := (original 51 (by omega) (by decide)).trans p51
    have one (j : ℕ) (h : j∈([51] : List ℕ)) : j<63 := by simp at h;omega
    obtain ⟨z,saveParent,parent,z63,zi,zo,heapZ⟩:=saveValues (R:=R) (frame:=frame) (k:=13) (rs:=[51]) (xs:=[table])
      low (by change frame+13+1<R;omega) w63 one (by simp [w51]) (by intro j h;simp at h;omega)
    have z51 : z.mem 51=table := (heapZ _ (Or.inl (by omega))).trans w51
    have z52 : z.mem 52=n := (heapZ _ (Or.inl (by omega))).trans ((original 52 (by omega) (by decide)).trans p52)
    obtain ⟨t,savePublish,publishAt,t63,ti,to_,heapT⟩:=saveValues (R:=R) (frame:=frame) (k:=41) (rs:=[51]) (xs:=[table])
      low (by change frame+41+1<R;omega) z63 one (by simp [z51]) (by intro j h;simp at h;omega)
    obtain ⟨a,load,a8,a9,ai,ao,heapA⟩:=sources t ((heapT _ (Or.inl (by omega))).trans z51)
      ((heapT _ (Or.inl (by omega))).trans z52) tableFit nFit
    have a63 := (heapA 63 (by decide) (by decide)).trans t63
    have aw (j : ℕ) (lk : j<frame+13) (ne8 : j≠8) (ne9 : j≠9) : a.mem j=w.mem j :=
      (heapA _ ne8 ne9).trans ((heapT _ (Or.inl (by omega))).trans (heapZ _ (Or.inl lk)))
    have a6 : a.mem 6=g :=
      (aw _ (by omega) (by decide) (by decide)).trans ((heapW _ (Or.inl (by omega))).trans v6)
    obtain ⟨b,move,b63,b62,bi,bo,heapB⟩:=switching (R:=R) a a63 a6 (by omega) (by omega)
    have bw (j : ℕ) (lo : j<frame+13) (ne62 : j≠62) (ne63 : j≠63) (ne8 : j≠8) (ne9 : j≠9) : b.mem j=w.mem j :=
      (heapB _ ne62 ne63).trans (aw _ lo ne8 ne9)
    have b60 := (bw 60 (by omega) (by decide) (by decide) (by decide) (by decide)).trans
      ((heapW 60 (Or.inl (by omega))).trans ((heapV 60 (Or.inl (by omega))).trans uData.2.1))
    have b53 := (bw 53 (by omega) (by decide) (by decide) (by decide) (by decide)).trans
      ((heapW 53 (Or.inl (by omega))).trans v53)
    have b52 := (bw 52 (by omega) (by decide) (by decide) (by decide) (by decide)).trans
      ((original 52 (by omega) (by decide)).trans p52)
    have b51 := (bw 51 (by omega) (by decide) (by decide) (by decide) (by decide)).trans w51
    have sortAt : sortRegisters.map b.mem=[src,dst,n] := by simp [sortRegisters,b60,b53,b52]
    obtain ⟨c,saveSort,sortStored,c63,ci,co,heapC⟩:=saveValues
      (R:=R) (frame:=g) (k:=13) gLow (by change g+13+3<R;omega) b63 sortSmall sortAt (by intro j h;simp at h;omega)
    have c52 := (heapC 52 (Or.inl (by omega))).trans b52
    have small52 (j : ℕ) (h : j∈([52] : List ℕ)) : j<63 := by simp at h;omega
    obtain ⟨e,saveCount,countStored,e63,ei,eo,heapE⟩:=saveValues (R:=R) (frame:=g) (k:=25) (rs:=[52]) (xs:=[n])
      gLow (by change g+25+1<R;omega) c63 small52 (by simp [c52]) (by intro j h;simp at h;omega)
    have e51 := (heapE 51 (Or.inl (by omega))).trans ((heapC 51 (Or.inl (by omega))).trans b51)
    obtain ⟨f,saveOrig,origStored,_,fi,fo,heapF⟩:=saveValues (R:=R) (frame:=g) (k:=31) (rs:=[51]) (xs:=[table])
      gLow (by change g+31+1<R;omega) e63 one (by simp [e51]) (by intro j h;simp at h;omega)
    have parked := (heapF 62 (Or.inl (by omega))).trans ((heapE 62 (Or.inl (by omega))).trans ((heapC 62 (Or.inl (by omega))).trans b62))
    obtain ⟨d,recover,d63,di,doo,heapD⟩:=returning f parked (by omega : frame<R)
    have db (j : ℕ) (ne : j≠63) (apart13 : j < g+13 ∨ g+16 ≤ j) (apart25 : j≠g+25) (apart31 : j≠g+31) : d.mem j=b.mem j :=
      (heapD _ ne).trans ((heapF _ (by simp only [List.length_cons,List.length_nil];omega)).trans
        ((heapE _ (by simp only [List.length_cons,List.length_nil];omega)).trans (heapC _ apart13)))
    have below (j : ℕ) (lo : j<g+13) (ne : j≠63) : d.mem j=b.mem j := db j ne (Or.inl lo) (by omega) (by omega)
    have da (j : ℕ) (lo : j<g+13) (ne62 : j≠62) (ne63 : j≠63) : d.mem j=a.mem j :=
      (below j lo ne63).trans (heapB _ ne62 ne63)
    have inFrame (j : ℕ) (hi : 128 ≤ j) (small : j<g+13) : d.mem j=t.mem j :=
      (da j small (by omega) (by omega)).trans (heapA _ (by omega) (by omega))
    have lowWord (j : ℕ) (tiny : j<g+13) (ne62 : j≠62) (ne63 : j≠63) : d.mem j=a.mem j := da j tiny ne62 ne63
    refine ⟨d,.seq restore (.seq saveStack (.seq saveDepth (.seq saveParent
      (.seq savePublish (.seq load (.seq move (.seq saveSort (.seq saveCount (.seq saveOrig recover))))))))),?_,
      di.trans (fi.trans (ei.trans (ci.trans (bi.trans (ai.trans (ti.trans (zi.trans (wi.trans (vi.trans ui))))))))),
      doo.trans (fo.trans (eo.trans (co.trans (bo.trans (ao.trans (to_.trans (zo.trans (wo.trans (vo.trans uo))))))))),?_⟩
    · refine ⟨d63,(lowWord 6 (by omega) (by decide) (by decide)).trans a6,
        (lowWord 60 (by omega) (by decide) (by decide)).trans ((aw _ (by omega) (by decide) (by decide)).trans
          ((heapW _ (Or.inl (by omega))).trans ((heapV _ (Or.inl (by omega))).trans uData.2.1))),
        (lowWord 8 (by omega) (by decide) (by decide)).trans a8,(lowWord 9 (by omega) (by decide) (by decide)).trans a9,
        ?_,?_,(inFrame _ (by omega) (by omega)).trans ((heapT _ (Or.inl (by omega))).trans (by simpa using parent 0 (by simp))),
        (inFrame _ (by omega) (by omega)).trans (by simpa using publishAt 0 (by simp)),?_,?_,?_⟩
      · intro j jb
        have h : j<2 := jb
        exact (inFrame _ (by omega) (by omega)).trans ((heapT _ (Or.inl (by omega))).trans ((heapZ _ (Or.inr (by change frame+13+1≤frame+30+j;omega))).trans
          ((heapW _ (Or.inl (by omega))).trans (stackStored j jb))))
      · intro j jb
        have h : j<3 := jb
        exact (inFrame _ (by omega) (by omega)).trans ((heapT _ (Or.inl (by omega))).trans ((heapZ _ (Or.inr (by change frame+13+1≤frame+32+j;omega))).trans (depthStored j jb)))
      · intro j jb
        have hj : j<3 := jb
        exact (heapD _ (by omega)).trans ((heapF _ (Or.inl (by omega))).trans
          ((heapE _ (Or.inl (by omega))).trans (sortStored j jb)))
      · exact (heapD _ (by omega)).trans ((heapF _ (Or.inl (by omega))).trans (by simpa using countStored 0 (by simp)))
      · exact (heapD _ (by omega)).trans (by simpa using origStored 0 (by simp))
    · intro j lo aside
      obtain ⟨no13,no41,taskOff,orderOff,no25,no31⟩:=aside
      exact (db j (by omega) orderOff no25 no31).trans ((heapB _ (by omega) (by omega)).trans
        ((heapA _ (by omega) (by omega)).trans ((heapT _ (by simp only [List.length_cons,List.length_nil];omega)).trans ((heapZ _ (by simp only [List.length_cons,List.length_nil];omega)).trans
        ((heapW _ (by change _ ∨ frame+35≤j;omega)).trans ((heapV _ (by change _ ∨ frame+32≤j;omega)).trans
          (heapU _ (fun h=>by have := baseSmall j h;omega))))))))
  · have one (j : ℕ) (h : j∈([51] : List ℕ)) : j<63 := by simp at h;omega
    have two (j : ℕ) (h : j∈([52] : List ℕ)) : j<63 := by simp at h;omega
    refine ⟨(native_save_and_restore_errata_call_frame.2.2 96 baseRegisters baseSmall).2,
      (native_save_and_restore_errata_call_frame.2.2 30 stackRegisters stackSmall).1,
      (native_save_and_restore_errata_call_frame.2.2 32 depthRegisters depthSmall).1,
      (native_save_and_restore_errata_call_frame.2.2 13 [51] one).1,(native_save_and_restore_errata_call_frame.2.2 41 [51] one).1,?_,?_,
      (native_save_and_restore_errata_call_frame.2.2 13 sortRegisters sortSmall).1,
      (native_save_and_restore_errata_call_frame.2.2 25 [52] two).1,
      (native_save_and_restore_errata_call_frame.2.2 31 [51] one).1,?_⟩ <;>
      (dsimp [source,NativeErrataLayerRootHeader.recordRoot,switch,recover,cmds,Cmd.room,Expr.need];decide)
