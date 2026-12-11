-- Prove2me | solution 1 for DynApproxIdx.Main.native_ready_separated_query_side_transfer
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T01:15:48.14612+00:00
-- url     : https://prove2.me/submissions/c7b8c16c-eda9-4332-bc27-32da63f86b5d

import Definitions.hex_a5.hex_30.Def_DynApproxIdx_Main_NativeReadyBridgedSide
import Theorems.hex_17.hex_dc.Thm_DynApproxIdx_Main_native_compose_query_side_visits

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeReadyBridgedSide
open DynApproxIdx.Main.TemporarySideJournal (observe)
open DynApproxIdx.Main.NativeMaterializeLayerSide (SampleImage Unchanged updates)

private theorem ordered (q : ℕ) (ids : List ℕ) (m : ℕ→ℕ) (h : NativeSubstringPassInput.Handles m q ids) :
    NativeScatterNamedPlane.records q ids m := by
  induction ids generalizing q with
  | nil => simp [NativeScatterNamedPlane.records]
  | cons k ks ih =>
    obtain ⟨here,rest⟩:=h
    intro i hi
    cases i with
    | zero => exact here
    | succ i =>
      have hi' : i<ks.length := by simpa using hi
      have tail := ih (q+6) rest i hi'
      have address : q+6*(i+1)+5=q+6+6*i+5 := by omega
      change m (q+6*(i+1)+5)=ks[i]!
      rwa [address]

theorem solution : NativeReadyBridgedSide.Spec := by
  refine ⟨ordered,?_⟩
  intro σ w f N base q cursor low high journal copy ids p perm temp η c ready frameAt highAt lowAt jAt qAt endAt handles pcache tcache sampler wide
  refine ⟨⟨frameAt,jAt⟩,⟨pcache,tcache⟩,sampler,?_,wide⟩
  intro u state
  let trace:=updates copy p perm temp η ids c.coinPos
  obtain ⟨coin,frameNow,_,_,sampled,_,_,registers,_,_,keep⟩:=state
  obtain ⟨lowFloor,highFloor,qFloor,fFloor,roof⟩:=ready.fits
  obtain ⟨loHi,hiQ,qF⟩:=ready.bands
  obtain ⟨pLo,jLo,tLo,tFlagLo⟩:=ready.below
  have limit : trace.log.length ≤ 2*ids.length ∧ ∀a∈trace.log,∃j<N,a=p.querySide+j ∨ a=p.queryFlag+j := by
    cases copy
    · simp [trace,updates]
    · have h:=native_compose_query_side_visits w p perm temp η c.coinPos ids
      simp only [trace,updates,if_true]
      exact ⟨h.2.2.2.1,fun i hi=>by
        obtain ⟨j,hj,out⟩:=h.2.2.2.2 i hi
        exact ⟨j,ready.names _ hj,out⟩⟩
  have guarded (i : ℕ) (lo : high ≤ i) (frameOK : i<f+6 ∨ f+10 ≤ i) (off : i≠f+16) :
      u.mem i=c.mem i := by
    have journalHi : journal+trace.log.length≤high :=
      (Nat.add_le_add_left limit.1 _).trans jLo
    have saved : Unchanged f cursor low journal ids trace i := by
      refine ⟨by omega,.inr (pLo.trans lo),fun j hj=>by have := ready.names j hj;omega,
        .inr (journalHi.trans lo),?_,frameOK,off⟩
      intro hit
      obtain ⟨j,hj,e|e⟩:=limit.2 i hit <;> omega
    exact keep _ saved
  have preserved61 : (u.mem 61).toNat=(c.mem 61).toNat := by
    exact (List.cons.inj (show (u.mem 61).toNat::_=(c.mem 61).toNat::_ from registers)).1
  have preserved59 : (u.mem 59).toNat=(c.mem 59).toNat := by
    exact (List.cons.inj (List.cons.inj (show (u.mem 61).toNat::(u.mem 59).toNat::_=(c.mem 61).toNat::(c.mem 59).toNat::_ from registers)).2).1
  refine ⟨⟨fFloor,by omega,qFloor,lowFloor,highFloor,by omega,by omega,by omega⟩,
    ⟨frameNow,?_,?_,preserved61.trans qAt,preserved59.trans endAt⟩,⟨.inr hiQ,.inl loHi⟩,?_,?_⟩
  · exact (congrArg BitVec.toNat (guarded f (by omega) (.inl (by omega)) (by omega))).trans highAt
  · exact (congrArg BitVec.toNat (guarded (f+15) (by omega) (.inr (by omega)) (by omega))).trans lowAt
  · intro i hi
    have shaped := ordered q ids (observe c).mem handles i hi
    exact (congrArg BitVec.toNat (guarded _ (by omega) (.inl (by omega)) (by omega))).trans shaped
  · intro i hi
    have pos : 1 < cap σ := by omega
    refine ⟨ready.names i hi,?_,?_⟩
    · unfold NativePatchRelay.bit
      split <;> omega
    · cases copy
      · simp [NativeMaterializeLayerSide.side,NativePatchRelay.bit]
      · exact sampled i hi rfl
