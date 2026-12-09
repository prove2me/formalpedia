-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_prefix_tape_agreement
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:15:56.483405+00:00
-- url     : https://prove2.me/submissions/0d9a5511-1bb8-47d4-a07b-84fd9cf8c7d4

import Definitions.hex_ba.hex_56.Def_DynApproxIdx_Main_NativeReplayBounds
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO
private theorem quietRead {w : ℕ} (L : BankProgram) (u : HostCursor w) (h:BankCompleted L u.machine) : coinHere L u=false :=by
  obtain ⟨⟨j,h⟩,_⟩:=h;simp [coinHere,h]
private theorem alreadyStopped {w : ℕ} (L:BankProgram) (ops:List (List ℕ)) (last:ℕ) (u:HostCursor w)
    (ω:ℕ→BitVec w) (h:BankCompleted L u.machine) (past:last≤u.operation) (n:ℕ) :
    (hostTick L ops last ω)^[n] u=u :=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [Function.iterate_succ_apply',ih];simp [hostTick,h,show ¬u.operation<last by omega]
private theorem tracePrefix {w : ℕ} (L:BankProgram) (ops:List (List ℕ)) (h H:ℕ) (hh:h≤H) (ω:ℕ→BitVec w) (u:HostCursor w) (N:ℕ)
    (coin:coinHere L ((hostTick L ops h ω)^[N] u)=true) :
    ∀ j≤N,(hostTick L ops H ω)^[j] u=(hostTick L ops h ω)^[j] u :=by
  intro j hj
  induction j with
  | zero=>rfl
  | succ j ih=>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih (by omega)]
    let s:=(hostTick L ops h ω)^[j] u
    change hostTick L ops H ω s=hostTick L ops h ω s
    by_cases read:BankCompleted L s.machine
    · have before:s.operation<h:=by
        by_contra! beyond
        have atEnd:(hostTick L ops h ω)^[N] u=s:=by
          rw [show N=(N-j)+j by omega,Function.iterate_add_apply]
          exact alreadyStopped L ops h s ω read beyond _
        rw [atEnd,quietRead L s read] at coin;contradiction
      simp [hostTick,read,before,show s.operation<H by omega]
    · simp [hostTick,read]
private theorem oraclePrefix {w : ℕ} (L:BankProgram) (ops:List (List ℕ)) (h H:ℕ) (le:h≤H)
    (tag:ℕ→ℕ→ℕ) (s:HostCursor w) (q:LaneCall (HostCursor w) w)
    (active:hostOracle L ops h tag s=some q):hostOracle L ops H tag s=some q:=by
  classical
  let z:ℕ→BitVec w:=fun _=>0
  let a:=hostTick L ops h z;let b:=hostTick L ops H z
  have x:∃n,coinHere L (a^[n] s)=true:=by
    by_contra fail
    unfold hostOracle at active;rw [dif_neg fail] at active;cases active
  have sameRun:=tracePrefix L ops h H le z s (Nat.find x) (Nat.find_spec x)
  have y:∃n,coinHere L (b^[n] s)=true:=⟨Nat.find x,by rw [show b^[Nat.find x] s=a^[Nat.find x] s from sameRun _ le_rfl];exact Nat.find_spec x⟩
  have less:Nat.find y≤Nat.find x:=Nat.find_min' y (by rw [show b^[Nat.find x] s=a^[Nat.find x] s from sameRun _ le_rfl];exact Nat.find_spec x)
  have eq:Nat.find y=Nat.find x:=le_antisymm less (Nat.find_min' x (by rw [←show b^[Nat.find y] s=a^[Nat.find y] s from sameRun _ less];exact Nat.find_spec y))
  let v:=a^[Nat.find x] s
  have atV:b^[Nat.find y] s=v:=eq ▸ sameRun _ le_rfl
  have free:¬BankCompleted L v.machine:=by intro read;have no:=quietRead L v read;exact Bool.noConfusion (no.symm.trans (Nat.find_spec x))
  have physical (word:BitVec w):hostTick L ops H (fun _=>word) v=hostTick L ops h (fun _=>word) v:=by simp [hostTick,free]
  unfold hostOracle at active ⊢
  rw [dif_pos x] at active
  rw [dif_pos y]
  change some ⟨tag v.operation v.machine.cpu.pc,fun word=>hostTick L ops h (fun _=>word) v⟩=some q at active
  change some ⟨tag (b^[Nat.find y] s).operation (b^[Nat.find y] s).machine.cpu.pc,fun word=>hostTick L ops H (fun _=>word) (b^[Nat.find y] s)⟩=some q
  rw [atV];simpa only [physical] using active
private theorem stableNone {S:Type} {w:ℕ} (ask:LaneOracle S w) (v:LaneCursor S)
    (noneHere:ask v.state=none) (xs:List (BitVec w)) : xs.foldl (laneSupply ask) v=v:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simpa [List.foldl_cons,laneSupply,noneHere] using ih
private theorem callsThrough {S:Type} {w:ℕ} (a b:LaneOracle S w) (agree:∀s q,a s=some q → b s=some q)
    (u:LaneCursor S) (xs:List (BitVec w)) (q:LaneCall S w)
    (active:a (xs.foldl (laneSupply a) u).state=some q) :
    xs.foldl (laneSupply b) u=xs.foldl (laneSupply a) u :=by
  induction xs generalizing u with
  | nil=>rfl
  | cons x xs ih=>
    cases ha:a u.state with
    | none=>rw [stableNone a u ha,ha] at active;contradiction
    | some cmd=>
      have hb:=agree _ _ ha
      simpa only [List.foldl_cons,laneSupply,ha,hb] using ih (u.feed cmd x) (by simpa only [List.foldl_cons,laneSupply,ha] using active)
theorem solution (R:Program) (cap slice k:ℕ) (σ:List Op) (short long w:ℕ) (le:short≤long) :
    (∀ (ω:ℕ→BitVec w) (n a:ℕ),demandAt (demand R cap slice k σ short w) ω n=some a →
      demandAt (demand R cap slice k σ long w) ω n=some a) ∧
    ∀ ω v,DemandMatches (demand R cap slice k σ long w) ω v → DemandMatches (demand R cap slice k σ short w) ω v := by
  let a:=oracle R cap slice k σ short w;let b:=oracle R cap slice k σ long w;let init:=initialCursor w k
  have coincide:∀ s q,a s=some q→b s=some q:=oraclePrefix _ _ short long le _
  have sub (ω:ℕ→BitVec w) (n key:ℕ) (used:demandAt (demand R cap slice k σ short w) ω n=some key) :
      demandAt (demand R cap slice k σ long w) ω n=some key:=by
    let words:=List.ofFn (fun j:Fin n=>ω j)
    let v:=lanePrefix a init words
    change (a v.state).map (fun q=>v.key q)=some key at used
    cases ha:a v.state with
    | none=>simp [ha] at used
    | some cmd=>
      have eq:lanePrefix b init words=v:=callsThrough a b coincide _ _ cmd ha
      change (b (lanePrefix b init words).state).map (fun q=>(lanePrefix b init words).key q)=some key
      rw [eq,coincide _ _ ha];simpa only [ha] using used
  exact ⟨sub,fun ω v matched n key h=>matched n key (sub ω n key h)⟩
