-- Prove2me | solution 1 for DynApproxIdx.Main.native_fallback_ledger_edit_floor
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T20:46:06.761182+00:00
-- url     : https://prove2.me/submissions/7de2bb8a-1cda-42cf-b7b5-66fc02053820

import Definitions.hex_72.hex_24.Def_DynApproxIdx_Main_NativeFallbackLedgerEditFloor
import Theorems.hex_d3.hex_26.Thm_DynApproxIdx_Main_native_rejected_live_edit_ready
import Theorems.hex_94.hex_d5.Thm_DynApproxIdx_Main_native_rejected_live_after_edit
import Theorems.hex_66.hex_6e.Thm_DynApproxIdx_Main_native_rejected_edit_handler_floor
import Theorems.hex_84.hex_b2.Thm_DynApproxIdx_Main_native_rejected_live_frame
import Theorems.hex_7b.hex_fb.Thm_DynApproxIdx_Main_native_count_cells_by_frame
import Theorems.hex_f0.hex_ba.Thm_DynApproxIdx_Main_native_raw_tree_depth_bound
import Theorems.hex_4c.hex_3c.Thm_DynApproxIdx_Main_native_ordered_sequence_splice

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeFallbackLedgerEditFloor
open DynApproxIdx.Main.NativeFallbackLedger (FallbackAt counted)
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant (editHistory isEdit)
open DynApproxIdx.Main.FixedScaleDispatch (machine startPc endPc commitPc Result)
open DynApproxIdx.Main.FixedScaleController (header observe)
open DynApproxIdx.Main.NativeFallbackImage (Fallback Fits windows outside)
open DynApproxIdx.Main.NativeCellCountFrame (cellsIn)
open DynApproxIdx.Main.NativeFallbackEditFrame (base)
open DynApproxIdx.Main.NativeEnterRejectedMode (pattern snapshot scratch width middle descriptor)
open DynApproxIdx.Main.NativeLetterIngress (Edit)
open DynApproxIdx.Main.SignatureArena (optCount nameLog spliceWords spliceTicks)
open DynApproxIdx.Main.NativeFallbackQueryOperation (machineOf hardPc)
open DynApproxIdx.Main.MeasuredSequence (Sound)
open DynApproxIdx.Main.OrderedNameTable (orderOps)
set_option maxHeartbeats 3000000

theorem textAtSucc (σ : List DynApproxIdx.Main.Op) (i : ℕ) (o : DynApproxIdx.Main.Op) (h : σ[i]?=some o) :
    textAt σ (i+1)=o.apply (textAt σ i) := by
  have hi : i < σ.length := (List.getElem?_eq_some_iff.mp h).1
  have ho : σ[i]=o := (List.getElem?_eq_some_iff.mp h).2
  simp only [textAt,List.take_add_one,List.getElem?_eq_getElem hi,List.foldl_append]
  simp [ho]

theorem completeFacts {w : ℕ} (P : Program) (η : ℕ→BitVec w) (c d : Config w) (t : ℕ)
    (hc : complete P η c=some d) (ht : time P η c=(t : ℕ∞)) :
    IsCompleted P (run P η c t) ∧ ∀j<t,¬IsCompleted P (run P η c j) := by
  classical
  unfold complete at hc
  split at hc
  · rename_i h
    have tf : time P η c=((Nat.find h : ℕ) : ℕ∞) := by
      unfold time
      exact le_antisymm (iInf_le_of_le _ (iInf_le_of_le (Nat.find_spec h) le_rfl))
        (le_iInf fun j=>le_iInf fun hj=>ENat.natCast_le_natCast.mpr (Nat.find_min' h hj))
    rw [ht] at tf
    have eq : t=Nat.find h := by exact_mod_cast tf
    subst eq
    exact ⟨Nat.find_spec h,fun j hj=>Nat.find_min h hj⟩
  · simp at hc

theorem leRealOf {x : ℕ∞} {n : ℕ} {b : ℝ} (h : x ≤ (n : ℕ∞)) (hb : (n : ℝ) ≤ b) : LeReal x b := by
  have fin : x ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top n) h
  obtain ⟨m,rfl⟩:=ENat.ne_top_iff_exists.mp fin
  exact ⟨m,rfl,le_trans (by exact_mod_cast (ENat.coe_le_coe.mp h)) hb⟩

theorem windowCard (U inv M : ℕ) : (windows U inv M).card ≤ 2*M+8 := by
  unfold windows
  refine (Finset.card_union_le _ _).trans ?_
  have := Finset.card_union_le (Finset.Ico (pattern U inv) (pattern U inv+M)) (Finset.Ico (snapshot U inv) (snapshot U inv+M))
  simp [NativeRawSearchSpace.workspace] at this ⊢
  omega

theorem histLen (σ : List DynApproxIdx.Main.Op) (i : ℕ) (o : DynApproxIdx.Main.Op) (h : σ[i]?=some o) :
    (editHistory σ (i+1)).length=(editHistory σ i).length+(if isEdit o then 1 else 0) := by
  unfold editHistory
  rw [List.take_add_one,h]
  simp only [Option.toList_some,List.filter_append,List.length_append]
  cases hb : isEdit o <;> simp [List.filter_cons,hb]

theorem histLe (σ : List DynApproxIdx.Main.Op) (i : ℕ) : (editHistory σ i).length ≤ i :=
  (List.length_filter_le _ _).trans (List.length_take_le _ _)

/-- All nonzero cells: at most the registers, the counter, the windows and the counted cells. -/
theorem usedBound {w : ℕ} (c : Config w) (U inv M : ℕ) :
    usedCells c ≤ cellsIn c.mem (counted U inv M)+((129+2*M+8 : ℕ) : ℕ∞) := by
  have split := (native_count_cells_by_frame.2.1 w c.mem (counted U inv M))
  unfold usedCells
  rw [split]
  have sub : {a | a∈(counted U inv M)ᶜ ∧ c.mem a ≠ 0} ⊆
      ((insert (header+2) (Finset.range 128 ∪ windows U inv M) : Finset ℕ) : Set ℕ) := by
    intro a ⟨h,_⟩
    simp only [counted,Set.mem_compl_iff,Set.mem_setOf_eq,not_and,not_not] at h
    by_cases lo : 128 ≤ a
    · by_cases h2 : a=header+2
      · simp [h2]
      · simp [h lo h2]
    · simp;omega
  have hc : cellsIn c.mem (counted U inv M)ᶜ ≤ ((129+2*M+8 : ℕ) : ℕ∞) := calc
    cellsIn c.mem (counted U inv M)ᶜ ≤ ((insert (header+2) (Finset.range 128 ∪ windows U inv M) : Finset ℕ) : Set ℕ).encard :=
        Set.encard_le_encard sub
    _ = ((insert (header+2) (Finset.range 128 ∪ windows U inv M)).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ ((129+2*M+8 : ℕ) : ℕ∞) := by
        have := (Finset.card_union_le (Finset.range 128) (windows U inv M)).trans
          (Nat.add_le_add (le_of_eq (Finset.card_range 128)) (windowCard U inv M))
        have := Finset.card_insert_le (header+2) (Finset.range 128 ∪ windows U inv M)
        exact_mod_cast (by omega : (insert (header+2) (Finset.range 128 ∪ windows U inv M)).card ≤ 129+2*M+8)
  exact add_le_add_right hc _

theorem replacementSound (e : Edit) (id : ℕ) : Sound orderOps (NativeRawBaseEditMeaning.replacement e id) := by
  cases e with
  | insertion a =>
    intro t ht
    simp [NativeRawBaseEditMeaning.replacement] at ht
    subst t
    constructor
  | deletion => simp [Sound,NativeRawBaseEditMeaning.replacement]

theorem nameLogLe (t : OrderedNameTable.Table) (U : ℕ) (h : optCount t ≤ U) :
    nameLog t ≤ NativeFallbackImage.nameBound U := by
  unfold nameLog NativeFallbackImage.nameBound
  exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1

theorem spliceLe (old : OrderedNameTable.Table) (e : Edit) (id i M : ℕ) (sound : Sound orderOps old)
    (hM : optCount old < M) :
    spliceWords old (NativeRawBaseEditMeaning.replacement e id) i e.oldLength ≤ 1100*NativeFallbackImage.spliceBound M^2 ∧
    spliceTicks old (NativeRawBaseEditMeaning.replacement e id) i e.oldLength ≤ 1700*NativeFallbackImage.spliceBound M^2 := by
  have h := native_ordered_sequence_splice.2 old (NativeRawBaseEditMeaning.replacement e id) i e.oldLength sound
    (replacementSound e id)
  have rc : optCount (NativeRawBaseEditMeaning.replacement e id) ≤ 1 := by cases e <;> simp [optCount,NativeRawBaseEditMeaning.replacement,MeasuredSequence.Tree.count]
  have mono : Nat.log 2 (optCount old+optCount (NativeRawBaseEditMeaning.replacement e id)+1)+1 ≤ NativeFallbackImage.spliceBound M := by
    unfold NativeFallbackImage.spliceBound
    exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  have sq := Nat.pow_le_pow_left mono 2
  exact ⟨h.1.trans (Nat.mul_le_mul_left _ sq),h.2.trans (Nat.mul_le_mul_left _ sq)⟩

theorem solution : NativeFallbackLedgerEditFloor.Spec := by
  intro levels power goodEdit goodQuery k σ w sc M X E N C floor image η good space budget i p e v u next T
    fits notGood inImage room inv fb handoff
  obtain ⟨vPc,vIn,⟨vK,vLen,vCount⟩,_⟩:=inv
  obtain ⟨res,coinU,_⟩:=handoff
  obtain ⟨u4,u5,u6,rest⟩:=res
  have dec : u.pc=endPc next ∧ (u.mem 45).toNat=p ∧ e.rawInput (observe u) ∧ u.input=[] ∧
      ∀ j,128 ≤ j → u.mem j=v.mem j := by
    cases e with
    | insertion a =>
      obtain ⟨p,h45,h46,hin,_,heap⟩:=rest
      exact ⟨p,h45,by simpa [observe,Edit.rawInput] using h46,hin,fun j hj=>by rw [heap j hj];rfl⟩
    | deletion =>
      obtain ⟨p,h45,hin,_,heap⟩:=rest
      exact ⟨p,h45,trivial,hin,fun j hj=>by rw [heap j hj];rfl⟩
  obtain ⟨uPc,u45,uRaw,uIn,uHeap⟩:=dec
  have uTag : (u.mem 4).toNat=e.tag := by cases e <;> exact u4
  have nI : (editHistory σ i).length ≤ i := histLe σ i
  have histS : (editHistory σ (i+1)).length=(editHistory σ i).length+1 := by
    rw [histLen σ i _ (by exact fits.index.1)];cases e <;> simp [isEdit,Edit.operation]
  generalize (editHistory σ i).length=n at nI histS fb
  obtain ⟨U,inv',B,top,t,L,old,live,nN,nonempty,names,radixB,MU,roomTop,cells,growthE,editC,queryC,floorTop⟩:=fb
  let s : NatState:=⟨fun j=>(v.mem j).toNat,[],[]⟩
  have descInv := live.scale.2.1
  have scratchR := live.scale.2.2
  have U256 := live.scale.1
  unfold descriptor at descInv
  unfold scratch at scratchR
  have vI : (v.mem (header+2)).toNat=i := vCount
  obtain ⟨⟨hσ,iN,NcapS⟩,valid,⟨tM,t1M,t1cap⟩,letters,_,⟨kfit,sc3⟩,⟨widthW,wpos,gateW,_⟩⟩:=fits
  have Ni : 1 ≤ N-n := by omega
  have E1 : E ≤ (N-n)*E := Nat.le_mul_of_pos_left E (by omega)
  have topInv : top ≤ inv' := by unfold width at roomTop;have := Nat.le_add_right top ((N-n)*E);omega
  have widthInv : width U < inv' := by unfold width;omega
  have T'eq : textAt σ (i+1)=(e.operation p).apply T := textAtSucc σ i _ hσ
  -- letters and radix
  have radixLe : e.radix B ≤ sc+1 := by
    cases e with
    | deletion => exact radixB
    | insertion a =>
      have mem : a∈textAt σ (i+1) := by rw [T'eq];simp [Edit.operation,Op.apply]
      have := letters a mem
      simp only [Edit.radix];omega
  have capPos : (sc+1)^3 < cap sc := by
    unfold cap
    calc (sc+1)^3 < (sc+3)^3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
      _ ≤ (sc+3)^8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have radix3 : (e.radix B)^3 < cap sc := lt_of_le_of_lt (Nat.pow_le_pow_left radixLe 3) capPos
  -- sizes
  have Tlen : T.length < M := tM
  have oldCount : optCount old=T.length := live.sound.2
  have tCount : optCount t ≤ U := by
    have := live.model.2.2.1
    change L.length=optCount t at this
    omega
  have nameB := nameLogLe t U tCount
  have allocB : NativeLetterIngress.allocated t e ≤ 1120*NativeFallbackImage.nameBound U^2 := by
    cases e with
    | deletion => simp [NativeLetterIngress.allocated]
    | insertion a => simp only [NativeLetterIngress.allocated];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nameB 2)
  have usedB : NativeRawBaseReplacement.used e ≤ 13 := by cases e <;> simp [NativeRawBaseReplacement.used,Edit.newLength]
  have splB (id : ℕ) := spliceLe old e id p M live.sound.1 (by omega)
  have scaleB : NativeRunRejectedEdit.spliceScale T.length e.newLength ≤ NativeFallbackImage.spliceBound M := by
    unfold NativeRunRejectedEdit.spliceScale NativeFallbackImage.spliceBound
    have : e.newLength ≤ 1 := by cases e <;> simp [Edit.newLength]
    exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  have growthB (id : ℕ) : NativeLetterIngress.allocated t e+NativeRawBaseReplacement.used e+
      spliceWords old (NativeRawBaseEditMeaning.replacement e id) p e.oldLength+18 ≤ E := by
    have := (splB id).1
    unfold NativeFallbackImage.growth at growthE
    omega
  -- the live text in any register state with the same heap
  have liveAt (x : NatState) (hx : ∀ j,128 ≤ j → x.mem j=(u.mem j).toNat) :
      NativeRejectedLive.Live (cap sc) U inv' B top t L old T x :=
    native_rejected_live_frame (cap sc) U inv' B top t L old T s x live topInv
      (fun j lo _ _=>by rw [hx j lo,uHeap j lo])
  have roomReady : top+NativeLetterIngress.allocated t e+NativeRawBaseReplacement.used e+
      1100*(NativeRunRejectedEdit.spliceScale T.length e.newLength)^2 ≤ width U := by
    have h1 := Nat.mul_le_mul_left 1100 (Nat.pow_le_pow_left scaleB 2)
    have := growthB 0
    have := (splB 0).1
    unfold NativeFallbackImage.growth at growthE
    omega
  have spliceReady : ∀ id<L.length+1,top+NativeLetterIngress.allocated t e+NativeRawBaseReplacement.used e+
      spliceWords old (NativeRawBaseEditMeaning.replacement e id) p e.oldLength ≤ width U := by
    intro id _
    have := growthB id
    omega
  let root:=(u.mem FixedScaleController.directory).toNat
  have input : NativeRejectedEditHandler.Input sc w B top (pattern U inv') (snapshot U inv') (scratch U inv')
      (width U) (middle U) (descriptor U) inv' root p i t L e old T u := by
    refine ⟨⟨uTag,u45,uRaw,uIn⟩,⟨?_,by omega⟩,?_,⟨widthW,wpos,gateW⟩,?_,?_⟩
    · rw [uHeap _ (by decide)];exact vI
    · rw [uHeap _ (by decide)];simpa [s] using live.flag
    · unfold cap;exact lt_of_lt_of_le (by norm_num : 160 < 3^8) (Nat.pow_le_pow_left (by omega) 8)
    · intro x _ x4 x45 xRaw xHeap
      have r := native_rejected_live_edit_ready (cap sc) U inv' B top p t L old T e x (liveAt x xHeap)
        valid radix3 roomReady spliceReady x4 x45 xRaw
      rwa [xHeap _ (by decide)] at r
  obtain ⟨cost,endAt,id,L',costB,endB,endW,cursorFloor,pre,lenL',dPc,done,early,dIn,dOut,dCount,dFlag,img,cfg,frame,peak⟩:=
    native_rejected_edit_handler_floor sc w levels power B top (pattern U inv') (snapshot U inv') (scratch U inv')
      (width U) (middle U) (descriptor U) inv' root p i t L e old T goodEdit goodQuery η u uPc input
  let d:=run (machineOf levels power goodEdit goodQuery) η u cost
  have endTop : endAt+18 ≤ top+E := by have := growthB id;omega
  have fin : X+n*E+(18+(endAt-top)) ≤ X+(n+1)*E := by
    have : 18 ≤ E := le_trans (by unfold NativeFallbackImage.growth;omega) growthE
    rw [Nat.succ_mul];omega
  -- the cells before the edit
  have outsideU : cellsIn u.mem (counted U inv' M)=cellsIn v.mem (counted U inv' M) :=
    native_count_cells_by_frame.2.2.1 w v.mem u.mem _ (fun a ha=>by rw [uHeap a ha.1])
  have usedU : usedCells u ≤ ((X+n*E+(129+2*M+8) : ℕ) : ℕ∞) := by
    refine (usedBound u U inv' M).trans ?_
    rw [outsideU]
    push_cast
    have c2 : cellsIn v.mem (counted U inv' M) ≤ (X : ℕ∞)+(n : ℕ∞)*(E : ℕ∞) := by exact_mod_cast cells
    exact add_le_add_left c2 _
  -- the edit's cost
  have depth := native_raw_tree_depth_bound old live.sound.1
  rw [live.sound.2] at depth
  have depthM : NativeLetterIngress.treeDepth (old.map SignatureArena.encode) ≤ NativeFallbackImage.depthBound M := by
    refine depth.trans ?_
    unfold NativeFallbackImage.depthBound
    exact Nat.mul_le_mul_left _ (Nat.log_mono_right (by omega))
  have budgetC : NativeRejectedEditHandler.budget t old e p id ≤ C := by
    refine le_trans ?_ editC
    have durB : NativeLetterIngress.duration t (old.map SignatureArena.encode) e ≤
        1800*NativeFallbackImage.nameBound U^2+30+(4*NativeFallbackImage.depthBound M+30) := by
      cases e with
      | insertion a =>
        simp only [NativeLetterIngress.duration]
        have := Nat.mul_le_mul_left 1800 (Nat.pow_le_pow_left nameB 2);omega
      | deletion => simp only [NativeLetterIngress.duration];omega
    have tick := (splB id).2
    have := Nat.mul_le_mul_left (NativeRunRejectedEdit.program.emit.size+2)
      (show NativeLetterIngress.duration t (old.map SignatureArena.encode) e+35+
        spliceTicks old (NativeRawBaseEditMeaning.replacement e id) p e.oldLength ≤
        1800*NativeFallbackImage.nameBound U^2+30+(4*NativeFallbackImage.depthBound M+30)+35+
        1700*NativeFallbackImage.spliceBound M^2 by omega)
    unfold NativeRejectedEditHandler.budget NativeCommitRejectedEdit.work NativeFallbackImage.editCost
    omega
  have commitNe : ∀ j,j=NativeRejectedHardQuery.commitCell → j=header+2 := by
    intro j h;rw [h];rfl
  have keepAt (j : ℕ) (lo : 128 ≤ j) (nc : j≠header+2)
      (nw : ¬NativeRunRejectedEdit.writes (width U) inv' (middle U) (descriptor U) top endAt id j) :
      d.mem j=v.mem j :=
    (frame j lo (fun h=>nc (commitNe j h)) nw).trans (uHeap j lo)
  have topLo : 160 < top := live.arena.1
  have keepHdr (j : ℕ) (lo : 128 ≤ j) (hi : j < 141) (n2 : j≠header+2) (n3 : j≠header+3) (n8 : j≠header+8)
      (n9 : j≠header+9) (n10 : j≠header+10) : d.mem j=v.mem j := by
    refine keepAt j lo n2 ?_
    intro hw
    simp only [NativeRunRejectedEdit.writes,NativeRawBasePublish.changed,List.mem_cons,List.not_mem_nil,
      NativeFallbackEditFrame.rootCell,base,FixedScaleController.directory,width,middle,descriptor,or_false] at hw
    omega
  have T'len : ((e.operation p).apply T).length+1 < cap sc := by rw [←T'eq];exact t1cap
  have scCap : sc < cap sc := by
    unfold cap;exact lt_of_lt_of_le (by omega) (Nat.le_self_pow (by norm_num) (sc+3))
  have T'let : ∀ a∈(e.operation p).apply T,a < cap sc := by
    rw [←T'eq];intro a ha;have := letters a ha;omega
  have newLen : e.newLength ≤ 1 := by cases e <;> simp [Edit.newLength]
  have h7 : (d.mem (header+7)).toNat=U := by
    rw [keepHdr (header+7) (by simp [header]) (by simp [header]) (by simp [header]) (by simp [header])
      (by simp [header]) (by simp [header]) (by simp [header])]
    exact live.cursor.2.2.2
  have after := native_rejected_live_after_edit (cap sc) U inv' B top endAt p id t L L' old T e (observe u) (observe d)
    (liveAt (observe u) (fun _ _=>rfl)) nonempty pre img cfg dFlag h7 T'let T'len (by omega) (by omega)
  have liveD := native_rejected_live_frame (cap sc) U inv' (e.radix B) endAt (e.dictionary t) L'
    (NativeRawBaseEditMeaning.edited e old p id) ((e.operation p).apply T) (observe d) ⟨fun j=>(d.mem j).toNat,[],[]⟩
    after.1 (by omega) (fun _ _ _ _=>rfl)
  refine ⟨cost,[],done,early,?_,?_,by rw [List.append_nil];exact dOut,by cases e <;> trivial,fun g=>absurd g notGood⟩
  · intro j hj
    refine leRealOf ((peak j hj).2.trans ?_) room
    have := Nat.mul_le_mul_right E nN
    calc usedCells u+((NativeRejectedEditHandler.budget t old e p id : ℕ) : ℕ∞)
        ≤ ((X+n*E+(129+2*M+8) : ℕ) : ℕ∞)+(C : ℕ∞) := add_le_add usedU (ENat.natCast_le_natCast.mpr budgetC)
      _ ≤ ((129+X+N*E+2*M+8+C : ℕ) : ℕ∞) := by
        rw [←ENat.natCast_add];exact ENat.natCast_le_natCast.mpr (by nlinarith)
  · have count' : (d.mem (header+2)).toNat=i+1 := dCount
    refine ⟨dPc,dIn,⟨?_,?_,count'⟩,inImage _ _ _ _ ?_⟩
    · rw [keepHdr header (by simp [header]) (by simp [header]) (by simp [header]) (by simp [header])
        (by simp [header]) (by simp [header]) (by simp [header])];exact vK
    · rw [T'eq];exact after.1.cursor.2.2.1
    · classical
      let S : Finset ℕ:=[header+8,FixedScaleController.directory,header+3,header+9,header+10,width U+id,inv'+id,
          NativeFallbackEditFrame.rootCell,NativeRejectedHardQuery.commitCell].toFinset ∪ Finset.Ico top endAt ∪
          Finset.Ico (middle U) (middle U+3) ∪ Finset.Ico (descriptor U) (descriptor U+6)
      have cardS : S.card ≤ 18+(endAt-top) := by
        have l9 := List.toFinset_card_le [header+8,FixedScaleController.directory,header+3,header+9,header+10,width U+id,inv'+id,
          NativeFallbackEditFrame.rootCell,NativeRejectedHardQuery.commitCell]
        have u1 := Finset.card_union_le ([header+8,FixedScaleController.directory,header+3,header+9,header+10,width U+id,inv'+id,
          NativeFallbackEditFrame.rootCell,NativeRejectedHardQuery.commitCell].toFinset ∪ Finset.Ico top endAt ∪
          Finset.Ico (middle U) (middle U+3)) (Finset.Ico (descriptor U) (descriptor U+6))
        have u2 := Finset.card_union_le ([header+8,FixedScaleController.directory,header+3,header+9,header+10,width U+id,inv'+id,
          NativeFallbackEditFrame.rootCell,NativeRejectedHardQuery.commitCell].toFinset ∪ Finset.Ico top endAt)
          (Finset.Ico (middle U) (middle U+3))
        have u3 := Finset.card_union_le [header+8,FixedScaleController.directory,header+3,header+9,header+10,width U+id,inv'+id,
          NativeFallbackEditFrame.rootCell,NativeRejectedHardQuery.commitCell].toFinset (Finset.Ico top endAt)
        simp only [Nat.card_Ico,List.length_cons,List.length_nil] at l9 u1 u2 u3
        change (_ ∪ _ ∪ _ ∪ _ : Finset ℕ).card ≤ _
        omega
      have wS : ∀ j,NativeRunRejectedEdit.writes (width U) inv' (middle U) (descriptor U) top endAt id j → j∈S := by
        intro j hw
        have mL : ∀ x∈[header+8,FixedScaleController.directory,header+3,header+9,header+10,width U+id,inv'+id,
            NativeFallbackEditFrame.rootCell,NativeRejectedHardQuery.commitCell],x∈S := fun x hx=>
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr hx)))
        unfold NativeRunRejectedEdit.writes at hw
        rcases hw with h|h|h|h|h|h|h|h|h
        · exact mL j (by unfold NativeRawBasePublish.changed at h;simp only [List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with h|h|h <;> simp [h])
        · exact mL j (by simp [h])
        · exact mL j (by simp [h])
        · exact mL j (by simp [h])
        · exact mL j (by simp [h])
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.mpr h)))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.mpr h))
        · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr h)
        · exact mL j (by simp [h])
      let n' : ℕ → BitVec w:=fun a=>if a∈counted U inv' M then d.mem a else u.mem a
      have eqD : cellsIn d.mem (counted U inv' M)=cellsIn n' (counted U inv' M) :=
        native_count_cells_by_frame.2.2.1 w _ _ _ (fun a ha=>by simp [n',ha])
      have stepU : cellsIn n' (counted U inv' M) ≤ cellsIn u.mem (counted U inv' M)+(S.card : ℕ∞) :=
        native_count_cells_by_frame.1 w u.mem n' _ _ (fun a ha=>by
          by_cases hin : a∈counted U inv' M
          · simp only [n',hin,if_true]
            refine frame a hin.1 (fun h=>ha (by rw [h];simp [S])) (fun hw=>ha (wS a hw))
          · simp [n',hin])
      have shift : (N-n)*E=(N-(n+1))*E+E := by
        rw [show N-n=(N-(n+1))+1 by omega,Nat.add_mul,one_mul]
      rw [histS]
      refine ⟨U,inv',e.radix B,endAt,e.dictionary t,L',NativeRawBaseEditMeaning.edited e old p id,?_,?_,after.2,?_,radixLe,MU,?_,?_,growthE,editC,queryC,?_⟩
      · rw [T'eq];exact liveD
      · omega
      · omega
      · omega
      · rw [eqD]
        refine stepU.trans ?_
        rw [outsideU]
        calc cellsIn v.mem (counted U inv' M)+(S.card : ℕ∞) ≤ ((X+n*E : ℕ) : ℕ∞)+((18+(endAt-top) : ℕ) : ℕ∞) :=
              add_le_add cells (by exact_mod_cast cardS)
          _ ≤ ((X+(n+1)*E : ℕ) : ℕ∞) := by
              rw [←ENat.natCast_add];exact ENat.natCast_le_natCast.mpr fin
      · exact le_trans floorTop cursorFloor
