-- Prove2me | solution 1 for DynApproxIdx.Main.native_execute_sampled_query_directory_step
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T00:33:33.302966+00:00
-- url     : https://prove2.me/submissions/c2717ec5-b586-4d76-99c4-c043f538374c

import Definitions.hex_ca.hex_73.Def_DynApproxIdx_Main_NativeQueryDirectoryStep
import Theorems.hex_15.hex_7e.Thm_DynApproxIdx_Main_native_bind_fixed_scale_query_layer_arenas
import Theorems.hex_32.hex_67.Thm_DynApproxIdx_Main_native_preserve_query_level_controls_during_publication
import Theorems.hex_77.hex_be.Thm_DynApproxIdx_Main_native_advance_query_parse_level
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeQueryDirectoryStep
open DynApproxIdx.Main.FixedScaleQueryArena (frame)
open DynApproxIdx.Main.NativeNumericFormation (Pass wordsAt)
open DynApproxIdx.Main.NativeRunAndPublishQueryLayer (turn)
open DynApproxIdx.Main.SignatureArena (observe)
set_option maxHeartbeats 2600000

private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code,Block.size, *] <;> omega
private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem afterAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
  intro j hj;have where_:=h (A.length+j) (by simp;omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at where_
  simpa only [Nat.add_assoc] using where_
private theorem consecutive {w : ℕ} (P : Program) (η : ℕ → BitVec w) (s : Config w) (i j : ℕ) :
    run P η s (i+j)=run P η (run P η s i) j := by
  rw [Nat.add_comm i j,run,Function.iterate_add_apply]
  rfl
private theorem observed {w : ℕ} (c : Config w) : Matches (observe c) (view c) :=
  ⟨fun _ _=>rfl,rfl,rfl⟩

private theorem packetLength (pc : ℕ) : pc+(NativeRunQuerySidePackets.code pc).length=NativeRunQuerySidePackets.endAt pc := by
  have batch (e : ℕ) : e+(NativeReadSideBatch.code e).length=NativeReadSideBatch.endAt e := by
    rw [NativeReadSideBatch.code,List.length_append,List.length_append,List.length_append,blen,
      NativeMaterializedQuerySide.code,List.length_append,blen,TemporarySideJournal.lookupCode,List.length_append,blen]
    change _+(4+(TemporarySideJournal.route.emit.size+12+NativeMaterializedQuerySide.save.emit.size)+NativeReadSideBatch.advance.emit.size+1)=_
    unfold NativeReadSideBatch.endAt NativeReadSideBatch.afterAdvance NativeReadSideBatch.afterLookup NativeReadSideBatch.oneAt NativeMaterializedQuerySide.lookupEnd
    omega
  unfold NativeRunQuerySidePackets.code NativeRunQuerySidePackets.endAt NativeRunQuerySidePackets.restoreAt
    NativePermanentSidePackets.code NativePermanentSidePackets.endAt
  simp only [List.length_append,blen]
  have h:=batch (NativePermanentSidePackets.scanAt (NativeRunQuerySidePackets.sampleAt pc))
  unfold NativePermanentSidePackets.scanAt NativeRunQuerySidePackets.sampleAt at h ⊢
  omega
private theorem layerLength (mode : Pass) (pc : ℕ) :
    pc+(NativeRunAndPublishQueryLayer.code mode pc).length=NativeRunAndPublishQueryLayer.endAt mode pc := by
  unfold NativeRunAndPublishQueryLayer.code NativeRunAndPublishQueryLayer.endAt NativeRunAndPublishQueryLayer.tailAt
    NativeSampledWholeLayer.code NativeSampledWholeLayer.endAt NativeSampledWholeLayer.treeAt
  simp only [List.length_append,blen]
  have h:=packetLength (NativeSampledWholeLayer.sampleAt mode pc)
  unfold NativeSampledWholeLayer.sampleAt at h ⊢
  omega

private theorem wordsSame {m n : ℕ→ℕ} {a : ℕ} {xs : List ℕ}
    (atWords : wordsAt m a xs) (same : ∀j<xs.length,n (a+j)=m (a+j)) : wordsAt n a xs :=
  fun i hi=>(same i hi).trans (atWords i hi)

theorem solution : NativeQueryDirectoryStep.Spec := by
  constructor
  · intro σ w U H N j depth rate pc mode η P c ready entry stored
    let f:=frame U H
    obtain ⟨big,capNames,jLive,hFit,fFit,depthFit,fAt,controlAt,wBind,wBump,prep⟩:=ready
    have low : 128 ≤ f := by
      unfold f FixedScaleQueryArena.frame FixedScaleQueryArena.limit
      omega
    unfold code at stored
    have bindCode := leftAt stored
    have middle := afterAt stored
    rw [blen] at middle
    have layerCode := leftAt middle
    have bumpCode := afterAt middle
    change At P (layerAt mode pc+(NativeRunAndPublishQueryLayer.code mode (layerAt mode pc)).length)
      (bump.emit.code (bumpAt mode pc)) at bumpCode
    rw [layerLength] at bumpCode
    obtain ⟨natU,bindEval,ctrl,sampler,relay,r59,r60,natIn,natOut,natHeap⟩:=
      native_bind_fixed_scale_query_layer_arenas.1 (cap σ) U H N j depth mode (observe c) big capNames
        (by omega) fFit depthFit fAt controlAt
    obtain ⟨a,aBound,aPC,aMatch,aEarly,aPeak⟩:=native_command_link (bind mode)
      (native_bind_fixed_scale_query_layer_arenas.2 mode) σ w wBind (observe c) natU 22 bindEval
      P η pc c entry bindCode (observed c)
    let u:=run P η c a
    have uCoin : u.coinPos=c.coinPos := (aPeak _ le_rfl).1
    have high (i : ℕ) (h : 128 ≤ i) : (observe u).mem i=natU.mem i := aMatch.mem i (.inr h)
    have layout : BoundLayout U H N j depth mode (observe c) (observe u) := by
      refine ⟨wordsSame ctrl (fun i _=>high _ (by omega)),wordsSame sampler (fun i _=>high _ (by omega)),
        wordsSame relay (fun i _=>high _ (by omega)),(aMatch.mem _ (.inl (by decide))).trans r59,
        (aMatch.mem _ (.inl (by decide))).trans r60,aMatch.input.trans natIn,aMatch.output.trans natOut,?_⟩
      intro i nReg nHeap region
      exact (aMatch.mem i region).trans (natHeap i nReg nHeap)
    obtain ⟨q,qReady,qRate⟩:=prep u layout uCoin
    obtain ⟨b,names,nodes,root,L',bBound,ext,len,model,spelled,atB,coins,perm,tmp,jAt,logAt,rowAt,
      r62,r63,r6,dict,data,width,r57,s58,s59,s60,frameLine,bIn,bOut,bEarly,bPeak⟩:=
      native_preserve_query_level_controls_during_publication
        σ w q.top q.src q.last f N q.base q.cursor q.work q.journal mode q.arena q.next q.width q.side q.names
          q.input q.sideSet q.ids q.table q.live q.planes q.permanent q.temporary u
          qReady.sampled qReady.retain qReady.plan qReady.lengths qReady.width P η (layerAt mode pc) aPC layerCode
    let v:=run P η u b
    have atCounter : (v.mem (f+24)).toNat=j := by
      rw [frameLine _ (by omega)]
      have keep : ¬NativeBindQueryLayerLayout.writes f (f+24) := by
        unfold NativeBindQueryLayerLayout.writes;omega
      change (observe u).mem (f+24)=j
      rw [layout.2.2.2.2.2.2.2 _ (by simp [NativeBindQueryLayerLayout.writtenRegs,NativeBindQueryLayerLayout.slots];omega)
        keep (.inr (by omega))]
      have cell := controlAt 0 (by change 0<5;decide)
      exact cell
    let natD:=(observe v).put (f+24) (j+1)
    have bumpEval := native_advance_query_parse_level.1 (cap σ) f j (observe v)
      low (by omega) (by omega) r63 atCounter
    obtain ⟨t,tBound,tPC,tMatch,tEarly,tPeak⟩:=native_command_link bump native_advance_query_parse_level.2
      σ w wBump (observe v) natD 1 bumpEval P η (bumpAt mode pc) v atB bumpCode (observed v)
    let d:=run P η v t
    have dRun : run P η c (a+b+t)=d := by rw [consecutive P η c (a+b) t,consecutive P η c a b]
    have unchanged (i : ℕ) (loc : Outside 64 i) (off : i≠f+24) : d.mem i=v.mem i :=
      BitVec.eq_of_toNat_eq ((tMatch.mem i loc).trans (by simp [natD,NatState.put,Function.update_of_ne off];rfl))
    refine ⟨a+b+t,u,v,q,names,nodes,root,L',?_,layout,uCoin,qReady,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · change b ≤ q.cost mode η u at bBound
      omega
    · exact ⟨ext,len,model,spelled,coins,perm,tmp,jAt,logAt,rowAt,r62,r63,r6,dict,data,width,r57,s58,s59,s60,frameLine,bIn,bOut⟩
    · rw [dRun];exact tPC
    · rw [dRun]
      change (d.mem (f+24)).toNat=j+1
      exact (tMatch.mem _ (.inr (by omega))).trans (by simp [natD,NatState.put])
    · rw [dRun,unchanged 63 (.inl (by decide)) (by omega)]
      exact r63
    · rw [dRun];exact unchanged
    · rw [dRun];exact (tPeak _ le_rfl).1
    · rw [dRun]
      exact tMatch.input.trans (bIn.trans layout.2.2.2.2.2.1)
    · rw [dRun]
      exact tMatch.output.trans (bOut.trans layout.2.2.2.2.2.2.1)
    · intro i hi
      by_cases ha : i<a
      · exact (aEarly i ha).2.2
      · by_cases hb : i<a+b
        · rw [show i=a+(i-a) by omega,consecutive]
          exact bEarly _ (by omega)
        · rw [show i=a+b+(i-(a+b)) by omega,consecutive P η c (a+b),consecutive P η c a b]
          exact (tEarly _ (by omega)).2.2
    · intro i hi
      by_cases ha : i ≤ a
      · exact (aPeak _ ha).2.trans (add_le_add le_rfl (ENat.natCast_le_natCast.mpr (by omega)))
      · have au : usedCells u ≤ usedCells c+a := (aPeak _ le_rfl).2
        by_cases hb : i ≤ a+b
        · rw [show i=a+(i-a) by omega,consecutive]
          calc
            _ ≤ usedCells u+b := bPeak _ (by omega)
            _ ≤ (usedCells c+a)+b := add_le_add au le_rfl
            _ ≤ ((usedCells c+a)+b)+t := le_add_of_nonneg_right zero_le
            _ = usedCells c+(a+b+t) := by simp only [add_assoc]
        · rw [show i=a+b+(i-(a+b)) by omega,consecutive P η c (a+b),consecutive P η c a b]
          have cv : usedCells v ≤ (usedCells c+a)+b := (bPeak _ le_rfl).trans (add_le_add au le_rfl)
          calc
            _ ≤ usedCells v+(i-(a+b):ℕ) := (tPeak _ (by omega)).2
            _ ≤ ((usedCells c+a)+b)+t := add_le_add cv (ENat.natCast_le_natCast.mpr (by omega))
            _ = usedCells c+(a+b+t) := by simp only [add_assoc]
  · intro mode pc
    unfold code endAt bumpAt layerAt
    simp only [List.length_append,blen]
    have h := layerLength mode (pc+(bind mode).emit.size)
    omega
