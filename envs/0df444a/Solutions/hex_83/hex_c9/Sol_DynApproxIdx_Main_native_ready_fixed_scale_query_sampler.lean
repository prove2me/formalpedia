-- Prove2me | solution 1 for DynApproxIdx.Main.native_ready_fixed_scale_query_sampler
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T02:20:32.358408+00:00
-- url     : https://prove2.me/submissions/257c974d-e8b8-4992-a4e9-ea0b8cf97a73

import Definitions.hex_cb.hex_bf.Def_DynApproxIdx_Main_NativeReadyFixedScaleSampler
import Theorems.hex_72.hex_69.Thm_DynApproxIdx_Main_fixed_scale_query_arena_geometry

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeReadyFixedScaleSampler
open DynApproxIdx.Main.FixedScaleQueryArena (work packets planes journal top limit frame sourceA sourceB)
open DynApproxIdx.Main.NativeBindBridgedQueryLayout (buffers rawEnd)
open DynApproxIdx.Main.NativeQuerySideControl (saved request)
open DynApproxIdx.Main.NativeSubstringPassInput (Handles)
open DynApproxIdx.Main.NativeLazyParseSide (cached cell)
open DynApproxIdx.Main.TemporarySideJournal (observe)
set_option maxHeartbeats 2600000

private theorem handleFrame {p : ℕ} {ids : List ℕ} {m n : ℕ→ℕ}
    (prior : Handles m p ids) (same : ∀i,p ≤ i → i < p+6*ids.length → n i=m i) : Handles n p ids := by
  induction ids generalizing p with
  | nil=>exact trivial
  | cons a xs ih =>
    refine ⟨(same _ (by omega) (by simp;omega)).trans prior.1,?_⟩
    exact ih prior.2 (fun i lo hi=>same i (by omega) (by simp;omega))

private theorem cacheFrame {w N side flags : ℕ} {m n : ℕ→BitVec w} {known : NativeLazyParseSide.Cache}
    (prior : cached m side flags N known) (sameS : ∀i< N,n (side+i)=m (side+i))
    (sameF : ∀i< N,n (flags+i)=m (flags+i)) : cached n side flags N known := by
  intro i hi
  have as := sameS i hi
  have af := sameF i hi
  have value := prior i hi
  unfold cell at value ⊢
  cases h : known i <;> rw [as,af] <;> simpa [h] using value

private theorem twiceCap {σ w : ℕ} (hb : 16*Nat.clog 2 (σ+3)≤ w) : 2*cap σ ≤ 2^w := by
  have low : 1 ≤ Nat.clog 2 (σ+3) := Nat.clog_pos (b:=2) (by decide) (by omega)
  have size := Nat.le_pow_clog (b:=2) (by decide) (σ+3)
  have big : cap σ ≤ 2^(8*Nat.clog 2 (σ+3)) := by
    unfold cap
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left size _
  calc
    _ ≤ 2*2^(8*Nat.clog 2 (σ+3)) := Nat.mul_le_mul_left _ big
    _ = 2^(1+8*Nat.clog 2 (σ+3)) := by rw [pow_add];rfl
    _ ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)

theorem solution : NativeReadyFixedScaleSampler.Spec := by
  intro σ w U H N j q logPtr mode ids perm temp c initial p
  let R:=cap σ
  let f:=frame U H
  let V:=limit U H
  let cursor:=packets U N H
  let low:=work U N j
  let first:=journal U H
  let h:=ids.length
  let last:=q+6*h
  let lim:=cursor+3*h
  obtain ⟨uLarge,nCap,jCap,fFit⟩:=initial.size
  obtain ⟨qFloor,lastEq⟩:=initial.suffix
  obtain ⟨pop,nameFit⟩:=initial.population
  obtain ⟨journalFloor,journalEnd⟩:=initial.journalAt
  obtain ⟨binary,prepare,finish,pSince,route,save,advance⟩:=initial.word
  obtain ⟨frameAt,qAt,endAt,topFit,dictFit⟩:=initial.registersAt
  obtain ⟨permanent,temporary⟩:=initial.caches
  have fitR : 0<R := by unfold R cap;positivity
  have wPos : 0<w := by
    have low : 1 ≤ Nat.clog 2 (σ+3) := Nat.clog_pos (b:=2) (by decide) (by omega)
    omega
  have VU : U ≤ V := by dsimp [V];unfold limit;omega
  have nFit : N ≤ U := by
    have c := Nat.mul_le_mul_right N (by omega : 1≤16*(H+1));simp at c;omega
  have fEq : f=80*V := rfl
  have fFloor : 128 ≤ f := by omega
  have fCap : f+32<R := fFit
  have qHigh : 76*V ≤ q := by
    cases mode <;> simp only [buffers,sourceA,sourceB] at qFloor <;> dsimp [V] at * <;> omega
  have lastHigh : last≤ f := by
    dsimp [last,h] at *
    rw [lastEq]
    cases mode <;> simp only [rawEnd,buffers,sourceA,sourceB] <;> dsimp [f,V] at * <;> omega
  have lastFit : last<R := by omega
  have oneFit : 1 < R := by
    have low := Nat.le_self_pow (by decide : 8≠0) (σ+3)
    unfold R cap
    omega
  have geom := fixed_scale_query_arena_geometry R 0 U H N 0 j (j/2) uLarge nCap jCap (by omega) fFit fitR oneFit
  obtain ⟨layout,workFloor,workSpace,packFit,logRoom,⟨permanentEnd,permanentFlagEnd,queryEnd,queryFlagEnd⟩,
    _,_⟩:=geom
  change TemporarySideJournal.Layout R N first p at layout
  change first ≤ logPtr at journalFloor
  change p.persistentSide+N ≤ top U H at permanentEnd
  change p.persistentFlag+N ≤ top U H at permanentFlagEnd
  change p.querySide+N ≤ top U H at queryEnd
  change p.queryFlag+N ≤ top U H at queryFlagEnd
  have topLess : top U H < V := by unfold top V limit;omega
  have workEnd : low+N≤cursor := workSpace
  have curFloor : 128 ≤ cursor := by change 128 ≤ low at workFloor;omega
  have limBefore : lim≤ p.persistentSide := by
    change cursor+3*N ≤ p.persistentSide at packFit
    change h≤N at pop
    dsimp [lim];omega
  have qSep : lim≤ q := by
    have earlier : p.persistentSide+N≤top U H := permanentEnd
    omega
  have journalFit : logPtr+2*h<R := by change logPtr+2*h≤top U H at journalEnd;omega
  have pHigh : p.persistentSide+N≤ f ∧ p.persistentFlag+N≤ f ∧ p.querySide+N≤ f ∧ p.queryFlag+N≤ f := by omega
  have savedFit : ∀j∈saved.map (observe c).mem++NativeRunQuerySidePackets.values p cursor low logPtr,j<R := by
    intro v hv
    have lastWord : (c.mem 59).toNat=last := endAt.trans lastEq.symm
    change v∈[(c.mem 61).toNat,(c.mem 59).toNat,(c.mem 6).toNat,(c.mem 50).toNat,p.persistentSide,
      p.persistentFlag,p.querySide,p.queryFlag,cursor,low,logPtr] at hv
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hv
    rcases hv with a|a|a|a|a|a|a|a|a|a|a <;> rw [a] <;> omega
  have firstFloor : 128 ≤ first := by
    have low := layout.floor
    have a := layout.pside
    have b := layout.pflag
    have cc := layout.qside
    have d := layout.qflag
    omega
  refine ⟨⟨fFloor,by omega,frameAt⟩,initial.arguments,savedFit,⟨prepare,finish⟩,
    ⟨by omega,workFloor,curFloor⟩,
    ⟨by omega,by omega,by change logPtr+2*h≤top U H at journalEnd;omega,
      pHigh.1,pHigh.2.1,pHigh.2.2.1,pHigh.2.2.2⟩,?_⟩
  intro d dF words qReg lastReg packet stays
  have req : (d.mem 40).toNat=p.persistentSide ∧ (d.mem 41).toNat=p.persistentFlag ∧ (d.mem 42).toNat=p.querySide ∧
      (d.mem 43).toNat=p.queryFlag ∧ (d.mem 35).toNat=cursor ∧ (d.mem 59).toNat=low ∧ (d.mem 60).toNat=logPtr := by
    simpa [request,NativeRunQuerySidePackets.values,TemporarySideJournal.observe,cursor,low] using words
  have old (i : ℕ) (lo : 128 ≤ i) (hi : i< f) : d.mem i=c.mem i := stays _ lo (.inl (by omega))
  have handles : Handles (observe d).mem q ids :=
    handleFrame initial.source (fun i lo hi=>congrArg BitVec.toNat (old i (by omega) (by change i< last at hi;omega)))
  have permSafe : cached d.mem p.persistentSide p.persistentFlag N perm :=
    cacheFrame permanent (fun i hi=>old _ (by have := layout.floor;omega) (by have := pHigh.1;omega))
      (fun i hi=>old _ (by have := layout.floor;have := layout.pside;omega) (by have := pHigh.2.1;omega))
  have tempSafe : cached d.mem p.querySide p.queryFlag N temp :=
    cacheFrame temporary
      (fun i hi=>old _ (by have := layout.floor;have := layout.pside;have := layout.pflag;omega)
        (by have := pHigh.2.2.1;omega))
      (fun i hi=>old _ (by have := layout.floor;have := layout.pside;have := layout.pflag;have := layout.qside;omega)
        (by have := pHigh.2.2.2;omega))
  have capBits := twiceCap binary
  have firstBits : first ≤ 2^w := by have := layout.limit;change first<R at this;omega
  have limBits : 2*lim<2^w := by have := limBefore;have := pHigh.1;omega
  refine ⟨wPos,pSince,route,save,advance,firstBits,layout,nameFit,journalFloor,journalFit,workFloor,workEnd,
    limBefore,limBits,by omega,curFloor,lastFit,by omega,.inr qSep,
    qReg.trans qAt,lastReg.trans (endAt.trans lastEq.symm),req.2.2.2.2.1,handles,req.1,req.2.1,req.2.2.1,
    req.2.2.2.1,packet,req.2.2.2.2.2.1,req.2.2.2.2.2.2,permSafe,tempSafe⟩
