-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_lane_round
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:27:48.930966+00:00
-- url     : https://prove2.me/submissions/35563a1a-01e6-456a-8335-8cc778d085f2

import Theorems.hex_61.hex_70.Thm_DynApproxIdx_Main_native_fifo_boots_physical_phase_boundary
import Theorems.hex_d6.hex_60.Thm_DynApproxIdx_Main_native_fifo_reaches_replay_service
import Theorems.hex_d3.hex_9e.Thm_DynApproxIdx_Main_native_fifo_finishes_serviced_boundary

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

private theorem runAdd {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (c : BankConfig w) (a b : ℕ) :
    bankRun L ω c (a+b)=bankRun L ω (bankRun L ω c a) b := by
  change (bankStep L ω)^[a+b] c=_
  rw [Nat.add_comm,Function.iterate_add_apply]
  rfl


private theorem blockedStep {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w)
    (h:BankCompleted L c) :bankStep L ω c=c := by
  obtain ⟨⟨i,cmd⟩,inp⟩:=h;simp [bankStep,step,cmd,inp,List.getElem?_map,BankInstr.coreOpcode]
private theorem bankFixed {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w)
    (h:bankStep L ω c=c) (n : ℕ) : bankRun L ω c n=c := by
  induction n with
  | zero=>rfl
  | succ n ih=> rw [runAdd,ih];exact h
private theorem noEarly {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (n : ℕ)
    (done:¬BankCompleted L (bankRun L ω c n)) : ∀j≤n,¬BankCompleted L (bankRun L ω c j) := by
  intro j hj block
  obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le hj
  apply done;rw [hv,runAdd,bankFixed L ω _ (blockedStep _ _ _ block)];exact block

private theorem firstComplete {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c d : BankConfig w) :
    bankComplete L ω c=some d ↔ ∃ n, d=bankRun L ω c n ∧ BankCompleted L d ∧ ∀ i<n,¬BankCompleted L (bankRun L ω c i) := by
  classical
  by_cases existsN:∃n,BankCompleted L (bankRun L ω c n)
  · rw [bankComplete,dif_pos existsN,Option.some.injEq]
    constructor
    · intro hd;subst d;exact ⟨_,rfl,Nat.find_spec existsN,fun _ h=>Nat.find_min existsN h⟩
    · rintro ⟨n,hd,done,no⟩
      have hn:Nat.find existsN=n:=by
        have a:=Nat.find_min' existsN (hd▸done)
        have b:¬Nat.find existsN<n:=fun h=>no _ h (Nat.find_spec existsN)
        omega
      rw [hn,hd]
  · rw [bankComplete,dif_neg existsN]
    constructor
    · intro h;cases h
    · rintro ⟨n,h,done,_⟩;exact (existsN ⟨n,h▸done⟩).elim


private theorem feedsAppend {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (start : Option (BankConfig w))
    (xs ys : List (List ℕ)) :
    bankStateFrom L ω start (xs++ys)=bankStateFrom L ω (bankStateFrom L ω start xs) ys := by
  induction xs generalizing start with
  | nil=>cases start <;>rfl
  | cons x xs ih=>cases start with
    | none=>cases ys <;>rfl
    | some c=>exact ih (bankComplete L ω (bankFeed c x))

private noncomputable def boundaryState {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (k : ℕ) (σ : List Op) (i : ℕ) :=
  bankStateFrom L ω (bankComplete L ω (bankInit w [k])) ((σ.map Op.words).take i)
private theorem stateZero {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (k : ℕ) (σ : List Op) :
    boundaryState L ω k σ 0=bankComplete L ω (bankInit w [k]) :=by
  unfold boundaryState;simp only [List.take_zero];cases bankComplete L ω (bankInit w [k]) <;>rfl
private theorem stateSucc {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (k : ℕ) (σ : List Op) (i : ℕ) (o : Op) (ho:σ[i]?=some o) :
    boundaryState L ω k σ (i+1)=(boundaryState L ω k σ i).bind (fun c=>bankComplete L ω (bankFeed c o.words)) :=by
  have atOp:(σ.map Op.words)[i]?=some o.words:=by simp [List.getElem?_map,ho]
  have inRange:i < (σ.map Op.words).length:=(List.getElem?_eq_some_iff.mp atOp).choose
  have same:(σ.map Op.words)[i]=o.words:=(List.getElem?_eq_some_iff.mp atOp).choose_spec
  unfold boundaryState;rw [List.take_succ_eq_append_getElem inRange,feedsAppend,same]
  cases bankStateFrom L ω (bankComplete L ω (bankInit w [k])) ((σ.map Op.words).take i) with
  | none=>rfl
  | some d=>simp only [Option.bind_some,bankStateFrom];cases bankComplete L ω (bankFeed d o.words) <;>rfl

private theorem beforeFrom {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (t : ℕ)
    (openNow:∀ j ≤ t,¬BankCompleted L (bankRun L ω c j)) (read:∃j,BankCompleted L (bankRun L ω c j)):
    ∃a,BankCompleted L (bankRun L ω (bankRun L ω c t) a):=by
  obtain ⟨j,h⟩:=read
  have large:t ≤ j:=by by_contra opposite;exact openNow j (by omega) h
  obtain ⟨a,rfl⟩:=Nat.exists_eq_add_of_le large
  exact ⟨a,(runAdd L ω c t a) ▸ h⟩
private theorem finishFrom {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c d : BankConfig w) (t : ℕ)
    (early:∀j ≤ t,¬BankCompleted L (bankRun L ω c j)) (h:bankComplete L ω (bankRun L ω c t)=some d):
    bankComplete L ω c=some d:=by
  obtain ⟨a,atD,closed,after⟩:=(firstComplete L ω _ _).1 h
  apply (firstComplete L ω _ _).2
  refine ⟨t+a,atD.trans (runAdd L ω c t a).symm,closed,?_⟩
  intro j hj;by_cases before:j ≤ t
  · exact early j before
  · obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le (by omega : t ≤ j)
    rw [runAdd];exact after b (by omega)

theorem solution (c : ℝ) (e cap : ℕ) (hc : 1<c) (flush : Flushes cap) (linked : LinkedProgramSpec) (scan : OracleScanSpec) (source : StreamingJobStepSpec)
    (ingress : ReplayIngressSpec) (clock : PhaseClockSpec) (queue : QueueBankKernelSpec) (frozen : FrozenSnapshotSpec) (sweep : RetirementBankSpec) :
    LaneKernels c e cap @LaneRound :=by
  intro K d R hK limit
  obtain ⟨cf,front⟩:=native_fifo_reaches_replay_service c e cap hc flush linked scan source ingress frozen K d R hK limit
  obtain ⟨ct,tail⟩:=native_fifo_finishes_serviced_boundary c e cap hc flush linked scan source clock queue frozen sweep K d R hK limit
  let cw:=max 12 (max cf ct)
  refine ⟨cw,?_⟩
  intro k hk σ valid w fit last validLast _ ω v paired
  have wideF:cf*widthReq k σ ≤ w:=(Nat.mul_le_mul_right _ (le_trans (le_max_left cf ct) (le_max_right 12 _))).trans fit
  have wideT:ct*widthReq k σ ≤ w:=(Nat.mul_le_mul_right _ (le_trans (le_max_right cf ct) (le_max_right 12 _))).trans fit
  have roomy:12*widthReq k σ ≤ w:=(Nat.mul_le_mul_right _ (le_max_left 12 _)).trans fit
  let slice:=initialSteps K;let L:=program R cap slice
  let good:=lanesFinish R k d w v
  let physical:=fun i=>PhysicalBoundary c e K R cap slice k σ last i ω v
  have f:=front k hk σ valid w wideF last validLast ω v paired
  have g:=tail k hk σ valid w wideT last validLast ω v paired
  have round (i : ℕ) (hi:i<last) (z : BankConfig w) (rz:boundaryState L ω k σ i=some z) (st:physical i z) (o : Op)
      (atO:σ[i]?=some o) (progress:OperationReturns L R k d ω v (bankFeed z o.words)) :
      ∃u,bankComplete L ω (bankFeed z o.words)=some u ∧ physical (i+1) u:=by
    obtain ⟨t,earlier,mid⟩:=f i hi z rz st o atO progress
    have later:OperationReturns L R k d ω v (bankRun L ω (bankFeed z o.words) t):=progress.imp id (beforeFrom L ω _ t earlier)
    obtain ⟨u,h,s⟩:=g i hi z rz st o atO t earlier mid later
    exact ⟨u,finishFrom L ω _ _ t earlier h,s⟩
  have onRead (i : ℕ) (hi:i ≤ last) : ∀z,boundaryState L ω k σ i=some z → physical i z:=by
    induction i with
    | zero=>
      intro z rz;rw [stateZero] at rz
      exact native_fifo_boots_physical_phase_boundary c e K hc hK frozen linked scan source R cap slice k hk σ last w ω v paired roomy z rz
    | succ i ih=>
      intro z rz;have before:i<last:=by omega
      have bound:i<σ.length:=by omega
      let o:=σ[i];have fetch:σ[i]?=some o:=List.getElem?_eq_getElem bound
      rw [stateSucc L ω k σ i o fetch] at rz
      cases prev:boundaryState L ω k σ i with
      | none=>simp [prev] at rz
      | some x=>
        simp only [prev,Option.bind_some] at rz
        obtain ⟨j,r,arr,_⟩:=(firstComplete L ω _ _).1 rz
        obtain ⟨y,ret,sy⟩:=round i before x prev (ih before.le x prev) o fetch (Or.inr ⟨j,r ▸ arr⟩)
        exact Option.some.inj (ret.symm.trans rz) ▸ sy
  intro i hi z prior _ o got
  have st:=onRead i hi.le z prior
  constructor
  · intro x done
    obtain ⟨j,r,arr,_⟩:=(firstComplete L ω _ _).1 done
    obtain ⟨y,ret,sy⟩:=round i hi z prior st o got (Or.inr ⟨j,r ▸ arr⟩)
    have weak:LaneBoundary R cap slice k σ last (i+1) v y:=sy.1
    exact Option.some.inj (ret.symm.trans done) ▸ weak
  · intro finite
    obtain ⟨x,ret,_⟩:=round i hi z prior st o got (Or.inl finite)
    exact ⟨x,ret⟩
