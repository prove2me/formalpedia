-- Prove2me | solution 1 for DynApproxIdx.Main.native_materialize_query_layer_sides
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T00:59:55.035976+00:00
-- url     : https://prove2.me/submissions/e2fe6276-3d28-49c9-9d36-5d8060e7f386

import Definitions.hex_10.hex_c1.Def_DynApproxIdx_Main_NativeMaterializeLayerSide
import Theorems.hex_da.hex_15.Thm_DynApproxIdx_Main_native_transfer_query_side_plane_for_tree_build
import Theorems.hex_4e.hex_bb.Thm_DynApproxIdx_Main_native_run_query_side_packets
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeMaterializeLayerSide
open DynApproxIdx.Main.NativeLazyParseSide (word)
open DynApproxIdx.Main.TemporarySideJournal (observe)
open DynApproxIdx.Main.NativePatchRelay (bit)
set_option maxHeartbeats 2300000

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

private theorem sampleLength (pc : ℕ) (copy : Bool) :
    pc+(sampledCode copy pc).length=bridgeAt copy pc := by
  cases copy
  · simp [sampledCode,bridgeAt]
  · simpa [sampledCode,bridgeAt] using packetLength pc

theorem solution : NativeMaterializeLayerSide.Spec := by
  constructor
  · intro σ w f N base q cursor low high journal pc copy ids p perm temp η P c ok entry installed
    let sampleBound := if copy then NativeRunQuerySidePackets.budget ids.length else 0
    let trace:=updates copy p perm temp η ids c.coinPos
    have fragment : At P (bridgeAt copy pc) ((bridge copy).emit.code (bridgeAt copy pc)) := by
      unfold code at installed
      have sub : At P (pc+(sampledCode copy pc).length) ((bridge copy).emit.code (bridgeAt copy pc)) := afterAt installed
      rwa [sampleLength] at sub
    have sampled :
        ∃ (t : ℕ),t ≤ sampleBound ∧ let u := run P η c t
          u.pc=bridgeAt copy pc ∧ SampleImage copy f N cursor low journal ids p perm temp η c u ∧
          (∀i<t,¬IsCompleted P (run P η c i)) ∧ ∀i≤t,usedCells (run P η c i)≤usedCells c+t := by
      cases copy
      · have state : SampleImage false f N cursor low journal ids p perm temp η c c := by
          refine ⟨rfl,ok.start.1,ok.caches.1,ok.caches.2,by simp,by simpa [updates] using ok.start.2,
            by intro i hi;simp [updates] at hi, rfl,rfl,rfl,fun _ _=>rfl⟩
        refine ⟨0,by simp [sampleBound],entry,state,by omega,?_⟩
        intro i hi
        have eq : i=0 := by omega
        simp [eq,run]
      · have placed : At P pc (NativeRunQuerySidePackets.code pc) := leftAt installed
        obtain ⟨t,time,loc,coin,frameAt,cacheP,cacheQ,bitAt,journalAt,logged,regAt,inAt,outAt,heap,early,peak⟩:=
          native_run_query_side_packets σ w f N base q cursor low journal pc ids p perm temp P η c (ok.sampled rfl) entry placed
        refine ⟨t,time,loc,⟨coin,frameAt,cacheP,cacheQ,?_,journalAt,logged,regAt,inAt,outAt,?_⟩,early,peak⟩
        · intro i hi _
          obtain ⟨b,seen,read⟩:=bitAt i hi
          have wPos : 0<w := by
            have wide := (ok.sampled rfl).widths.1
            have cl : 0<Nat.clog 2 (σ+3) := by
              by_contra! h
              have le := Nat.le_pow_clog (by decide : 1<2) (σ+3)
              rw [show Nat.clog 2 (σ+3)=0 by omega] at le
              simp at le
            have up := Nat.mul_pos (by omega : 0<8*(NativeQuerySideControl.prepare.degree+1)) cl
            exact up.trans_le wide
          have exactSide : side true perm (updates true p perm temp η ids c.coinPos) i=b := by
            change NativeSampledWholeLayer.selected perm (NativeAllQuerySides.visit p perm η ids temp c.coinPos) i=b
            unfold NativeSampledWholeLayer.selected
            rw [seen]
            rfl
          unfold bit
          rw [exactSide,read]
          cases b
          · simp [word,bit]
          · have h : 1 < 2^w := Nat.one_lt_pow (Nat.ne_of_gt wPos) (by decide)
            simp [word,bit,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
        · intro i h
          exact heap i h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2
    obtain ⟨t,tBound,uPC,uImage,uEarly,uPeak⟩:=sampled
    let u:=run P η c t
    obtain ⟨natD,stepD,endD,srcD,frameD,bitsD,inD,outD,keepD⟩:=
      native_transfer_query_side_plane_for_tree_build.1 (cap σ) f q low high N copy ids (bit (side copy perm trace))
        (observe u) (ok.bridge u uImage)
    obtain ⟨a,aBound,pcD,ag,earlyD,peakD⟩:=native_command_link (bridge copy)
      (native_transfer_query_side_plane_for_tree_build.2 copy) σ w ok.word (observe u) natD (5*ids.length+5) stepD
        P η (bridgeAt copy pc) u uPC fragment ⟨fun _ _=>rfl,rfl,rfl⟩
    let d:=run P η u a
    have dRun : run P η c (t+a)=d := consecutive P η c t a
    refine ⟨t+a,u,Nat.add_le_add tBound aBound,uImage,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact dRun ▸ pcD
    · rw [dRun];exact ((peakD _ le_rfl).1.trans uImage.1)
    · exact dRun ▸ ((ag.mem _ (.inl (by decide))).trans frameD)
    · exact dRun ▸ ((ag.mem _ (.inl (by decide))).trans srcD)
    · exact dRun ▸ ((ag.mem _ (.inl (by decide))).trans endD)
    · rw [dRun]
      intro i hi
      have low := (ok.bridge u uImage).room.2.2.2.2.1
      exact (ag.mem _ (.inr (by omega))).trans (bitsD i hi)
    · rw [dRun]
      intro i loc regs safe
      exact BitVec.eq_of_toNat_eq ((ag.mem _ loc).trans (keepD i regs safe))
    · exact dRun ▸ (ag.input.trans (inD.trans uImage.2.2.2.2.2.2.2.2.1))
    · exact dRun ▸ (ag.output.trans (outD.trans uImage.2.2.2.2.2.2.2.2.2.1))
    · intro i hi
      by_cases first : i<t
      · exact uEarly _ first
      · rw [show i=t+(i-t) by omega,consecutive]
        exact (earlyD _ (by omega)).2.2
    · intro i hi
      by_cases first : i≤t
      · exact (uPeak _ first).trans (add_le_add le_rfl (ENat.natCast_le_natCast.mpr (by omega)))
      · rw [show i=t+(i-t) by omega,consecutive]
        calc
          _ ≤ usedCells u+(i-t:ℕ) := (peakD _ (by omega)).2
          _ ≤ (usedCells c+t)+a := add_le_add (uPeak _ le_rfl) (ENat.natCast_le_natCast.mpr (by omega))
          _ = _ := by rw [ENat.natCast_add,add_assoc]
  · intro copy pc
    unfold code endAt
    rw [List.length_append,blen,←Nat.add_assoc,sampleLength]
