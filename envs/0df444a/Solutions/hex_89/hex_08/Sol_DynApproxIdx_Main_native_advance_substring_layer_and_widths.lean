-- Prove2me | solution 1 for DynApproxIdx.Main.native_advance_substring_layer_and_widths
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:48:28.125581+00:00
-- url     : https://prove2.me/submissions/86ef11ac-1711-42e8-8fd1-7c94e0a7a1f3

import Definitions.hex_bd.hex_71.Def_DynApproxIdx_Main_NativeFringeLayerWidthStep
import Theorems.hex_07.hex_da.Thm_DynApproxIdx_Main_native_place_both_substring_output_slabs
import Theorems.hex_8a.hex_2e.Thm_DynApproxIdx_Main_native_refresh_substring_fringe_widths
import Theorems.hex_c6.hex_4e.Thm_DynApproxIdx_Main_native_advance_measured_substring_layer
open DynApproxIdx.Main NumericParsePass NativeNumericFormation NativeNumericBatch NativeInternedParsePass RangeTree.RAM SignatureArena OrderedNameTable MeasuredSequence NativeOrderedLookup
namespace LayerControllerArena
theorem monotonePlaced {B R top top' m m' p} (a : Bin) (ok : placed B R top m p a)
    (later : top≤top') (same : ∀ i, 128 ≤ i → i<top → m' i=m i) : placed B R top' m' p a := by
  induction a generalizing p with
  | tip k n =>
    obtain ⟨lo,hi,row,rest⟩ := ok
    refine ⟨lo,by omega,?_,rest⟩
    intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
  | fork deg a b ia ib =>
    obtain ⟨lo,hi,row,ha,hb⟩ := ok
    refine ⟨lo,by omega,?_,?_,?_⟩
    · intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
    · rw [same (p+5) (by omega) (by omega)];exact ia ha
    · rw [same (p+6) (by omega) (by omega)];exact ib hb
theorem before {B R top m p} (t : Bin) (h : placed B R top m p t) : 128 ≤ p ∧ p+13 ≤ top := by
  cases t <;> exact ⟨h.1,h.2.1⟩
end LayerControllerArena
private theorem optTransport {B R top later} (x : Table) (s d : NatState) (r v : ℕ) (p : optionPlaced B R top s r x)
    (le : top≤later) (mem : d.mem v=s.mem r) (heap : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) : optionPlaced B R later d v x := by
  cases x with
  | none => exact mem.trans p
  | some t => change placed _ _ _ _ (d.mem v) _;rw [mem];exact LayerControllerArena.monotonePlaced _ p le heap
private theorem putEq (s : NatState) (r v j : ℕ) (h:j≠r) : (s.put r v).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne h]
open NativeFringeLayerController NativeFringeSlabPlacement NativeFringeLayerWidthStep NativeSubstringArmExecution
open NativeFragmentSplit NativeFragmentEndpoint NativeParseInfo SubstringFringeView
set_option maxHeartbeats 2500000
set_option maxRecDepth 11000
private theorem idBound {L ss : List ParseSymbol} {ids : List ℕ} (h : spells L ids ss) (i : ℕ) (hi:i∈ids) : i<L.length := by
  induction h with
  | nil=>cases hi
  | cons hit tail ih=>
    rcases List.mem_cons.mp hi with rfl|later
    · exact (List.getElem?_eq_some_iff.mp hit).choose
    · exact ih later

private theorem firstAll {P : Invocation→Prop} (w : Work) (proof : w.all P) : P w.first := by
  cases w with | one => exact proof | two => exact proof.1

private theorem quiet {i : ℕ} (hi:128 ≤ i) : i∉NativeFringeLayerController.touched := by
  unfold NativeFringeLayerController.touched NativeFragmentSplit.scratch NativeFragmentEndpoint.scratch NativeContextRead.scratch
    NativeSubstringArmExecution.changed NativeSubstringCompression.used registers fillRegs internRegs spliceRegisters splitRegisters joinWorkRegs
  simp [loaderPairs];omega

theorem solution : NativeFringeLayerWidthStep.Spec := by
  refine ⟨?_,fun mode=>⟨native_advance_measured_substring_layer.2 mode,native_refresh_substring_fringe_widths.2⟩⟩
  intro R wb j s valid
  let f:=j.work.first
  obtain ⟨ready,widths,low,heap,wbCap,wh,large⟩:=valid
  obtain ⟨k,w,u,L,t,l,r,kt,wt,tr,outputs,lbox,rbox,lcap,one,two,spell,fringe,sorted,bounded,ui,uo,frame⟩:=
    native_place_both_substring_output_slabs R j s ready
  obtain ⟨qlo,qout,outCap,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,all⟩:=ready
  obtain ⟨data,lastQ,hdrSep,_⟩:=firstAll _ all
  change NativeFringeLayerController.DataReady f R s at data
  obtain ⟨_,_,_,_,_,_,_,_,top,hl,hc,_,_,_,_,space,lastR,r63,_⟩:=data
  change f.job.last≤j.q at lastQ
  change f.header+11≤j.q ∨ j.out+19≤f.header at hdrSep
  change ∀i,i∉NativeFringeLayerController.touched → (i<j.q+10 ∨ j.q+19 ≤ i) →
    (i<j.out ∨ j.out+19 ≤ i) → (i<f.job.top ∨ f.job.top+w ≤ i) → (i<f.job.plan.dst ∨ f.job.last ≤ i) →
    (i<f.header+3 ∨ f.header+11 ≤ i) → u.mem i=s.mem i at frame
  change f.job.top+j.work.space≤wb at heap
  change wb+high j≤f.job.plan.dst at wbCap
  have nameCap : L.length≤high j := lcap
  have whic : wb+L.length<R := by omega
  have fLo : 128 ≤ f.header := by omega
  have below (i : ℕ) (lox : wb ≤ i) (hix:i < wb+high j) : u.mem i=s.mem i :=
    frame i (quiet (by omega)) (.inl (by omega)) (.inl (by omega)) (.inr (by omega)) (.inl (by omega)) (.inl (by omega))
  have beforeU : NativePatchRelay.widthPlane wb u.mem f.vocab := by
    intro i x hit
    have cap: i<f.vocab.length := (List.getElem?_eq_some_iff.mp hit).choose
    have bh : f.vocab.length≤high j := by simp [high,f]
    exact (below _ (by omega) (by omega)).trans (widths _ _ hit)
  have old63 : u.mem 63=f.header := (frame 63 (by decide)
    (.inl (by omega)) (.inl (by omega)) (.inl (by omega)) (.inl (by omega)) (.inl (by omega))).trans r63
  have old0 : u.mem f.header=wb := (frame f.header (quiet fLo) (by omega) (by omega)
    (.inr (by omega)) (.inr hl) (.inl (by omega))).trans wh
  have spansOK (b : Slab) (box : Within f b) : NativeRefreshFringeWidths.fits R wb L.length b := by
    obtain ⟨lo,hi⟩:=box
    exact ⟨by omega,by omega,.inr (by omega)⟩
  obtain ⟨d,refresh,newWidths,left,right,di,doo,rf⟩:=native_refresh_substring_fringe_widths.1 R wb f.job.top w f j.next u L t l r
    outputs beforeU low whic fLo hc (.inr (by omega)) (spansOK _ lbox) (spansOK _ rbox) old63 old0 large
  obtain ⟨pref,model,tree,top3,leftU,rightU,p9,p10,p7,p8,cover⟩:=outputs
  have keepU (i : ℕ) (nr:i∉NativeRefreshFringeWidths.touched) (ext:i < wb ∨ wb+L.length ≤ i) : d.mem i=u.mem i := by
    apply rf _ nr
    intro a hit
    have aLim : a<L.length := (List.mem_append.mp hit).elim (idBound leftU.2.1 a) (idBound rightU.2.1 a)
    omega
  have he (off : ℕ) : d.mem (f.header+off)=u.mem (f.header+off) :=
    keepU _ (by simp [NativeRefreshFringeWidths.touched];omega) (.inr (by omega))
  have outEq (off : ℕ) : d.mem (j.out+off)=u.mem (j.out+off) :=
    keepU _ (by simp [NativeRefreshFringeWidths.touched];omega) (.inr (by omega))
  have opt : optionPlaced f.job.base R (f.job.top+w) (d.put 50 (d.mem (f.header+4))) 50 t := by
    apply optTransport (top:=f.job.top+w) (later:=f.job.top+w) _ _ _ _ _ tree le_rfl
    · simpa [NatState.put] using he 4
    · intro i lo hi
      rw [putEq _ _ _ _ (by omega),putEq _ _ _ _ (by omega)]
      exact keepU i (by simp [NativeRefreshFringeWidths.touched];omega) (.inl (by omega))
  refine ⟨k+(3*(j.next.left.length+j.next.right.length)+7),w,d,L,t,l,r,?_,wt,.seq tr refresh,
    ⟨pref,model,opt,(he 3).trans top3,left,right,(he 9).trans p9,(he 10).trans p10,(he 7).trans p7,(he 8).trans p8,cover⟩,
    newWidths,nameCap,(outEq 1).trans one,(outEq 2).trans two,spell,fringe,sorted,bounded,di.trans ui,doo.trans uo,?_⟩
  · change k+(3*(j.next.left.length+j.next.right.length)+7)≤192*(NativeFragmentEndpoint.depth j.tree+1)+71+j.work.ticks+3*(j.next.left.length+j.next.right.length)+7
    omega
  · intro i safe a b c e g ext
    have x := Finset.notMem_union.mp safe
    exact (keepU i x.2 ext).trans (frame i x.1 a b c e g)
