-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_linear_snapshot_footprint
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:27:06.482977+00:00
-- url     : https://prove2.me/submissions/5064c16c-12b4-48aa-9466-96b84a08071d

import Definitions.hex_88.hex_b1.Def_DynApproxIdx_Main_NativeSnapshotHistory
import Theorems.hex_0e.hex_fc.Thm_DynApproxIdx_Main_online_fifo_controller
import Theorems.hex_5c.hex_7b.Thm_DynApproxIdx_Main_phase_history_bounds
import Theorems.hex_45.hex_12.Thm_DynApproxIdx_Main_canonical_replay_scripts
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO DynApproxIdx.Main.NativeFIFO.SnapshotArenas
set_option maxHeartbeats 1500000
private def patched {w : ℕ} (a : Layout) (f : ℕ→BitVec w) (c : Config w) : Config w:=
  {c with mem:=fun i=>if inSpan a.active a.size i then f i else c.mem i}
private theorem patchBudget {w base size n : ℕ} {a : Layout} (c : BankConfig w) (s : Config w) (xs : List Op)
    (b:a.active=base) (z:a.size=size) (log:EditArray (workerView c 0) base size n xs) :
    usedCells (patched a (fun i=>c.cells (snapshotBank,i)) s) ≤ usedCells s+(7*xs.length:ℕ) :=by
  let keys:=Finset.Ico base (base+7*xs.length)
  have sub:{i:ℕ | (patched a (fun i=>c.cells (snapshotBank,i)) s).mem i≠0}⊆{i:ℕ | s.mem i≠0}∪(keys:Set ℕ):=by
    intro i nz;change (if inSpan a.active a.size i then c.cells (snapshotBank,i) else s.mem i)≠0 at nz
    by_cases inside:inSpan a.active a.size i
    · rw [if_pos inside] at nz
      apply Or.inr;change i∈Finset.Ico base (base+7*xs.length);rw [Finset.mem_Ico]
      rw [b,z] at inside
      refine ⟨inside.1,?_⟩
      by_contra nf
      have address:i=base+7*xs.length+(i-(base+7*xs.length)):=by omega
      have zero:=log.2.2 (i-(base+7*xs.length)) (by unfold inSpan at inside;omega)
      exact nz (by change c.cells (snapshotBank,_)=0 at zero;rwa [←address] at zero)
    · exact Or.inl (by rwa [if_neg inside] at nz)
  calc
    _ ≤ ({i:ℕ | s.mem i≠0}∪(keys:Set ℕ)).encard:=Set.encard_mono sub
    _ ≤ usedCells s+(keys:Set ℕ).encard:=Set.encard_union_le _ _
    _=usedCells s+(7*xs.length:ℕ):=by rw [Set.encard_coe_eq_coe_finsetCard];simp [keys]

private theorem key {w b i : ℕ} (u : BankConfig w) : i∈bankKeys u b ↔ u.cells (b,i)≠0:=by
  unfold bankKeys;simp [Finset.mem_image,Prod.exists,Finsupp.mem_support_iff]
private theorem occupancy {w : ℕ} (u : BankConfig w) (b : ℕ) (x : Config w) (data : ∀ i,u.cells (b,i)=x.mem i) :
    usedCells x=((bankKeys u b).card:ℕ∞):=by
  let keys:=bankKeys u b
  have same:{i:ℕ | x.mem i≠0}=(keys:Set ℕ):=by
    ext i;change (x.mem i≠0) ↔ i∈bankKeys u b;rw [key,data]
  unfold usedCells;rw [same,Set.encard_coe_eq_coe_finsetCard]

private theorem queueGrowth (k cap:ℕ) (σ:List Op) (i:ℕ) :
    let p:=(onlineReplay k cap σ i).1
    p.queue.edits.length≤p.age ∧ p.logRev.length≤p.age :=by
  let good:=fun (v:ReplayController×ReplayGhost)=>v.1.queue.edits.length≤v.1.age ∧ v.1.logRev.length≤v.1.age
  have step (v:ReplayController×ReplayGhost) (hv:good v) (o:Op):good (replayTransition k cap v o):=by
    obtain ⟨q,h⟩:=hv
    have ln:(releasedEdit (some o)).length≤1:=by cases o <;> simp [releasedEdit]
    change (v.1.advance k cap o).queue.edits.length≤(v.1.advance k cap o).age ∧ (v.1.advance k cap o).logRev.length≤(v.1.advance k cap o).age
    unfold ReplayController.advance;split
    · simp
    · simp only [DeferredQueue.next,List.length_drop,List.length_append];omega
  have all (xs:List Op) (v:ReplayController×ReplayGhost) (hv:good v):good (xs.foldl (replayTransition k cap) v):=by
    induction xs generalizing v with
    | nil=>exact hv
    | cons o os ih=>exact ih _ (step v hv o)
  exact all (σ.take i) (replayInitial k) ⟨le_rfl,le_rfl⟩
private theorem ceiling (n:ℕ):2^Nat.clog 2 n≤2*n+1:=by
  by_cases small:n≤1
  · interval_cases n <;> decide
  · have high:=Nat.clog_pos (b:=2) (by decide) (show 1<n by omega)
    have lower:=Nat.pow_pred_clog_lt_self (b:=2) (by decide) (show 1<n by omega)
    generalize hn:Nat.clog 2 n=z at high lower ⊢
    cases z with
    | zero=>omega
    | succ z=>simp only [Nat.pred_succ,pow_succ] at lower ⊢;omega

theorem solution (cap k:ℕ) (flush:Flushes cap) (hk:1≤k) (σ:List Op) (valid:ValidSeq σ) (i:ℕ) (hi:i<σ.length)
    {w:ℕ} (R:Program) (h:History w) (c:BankConfig w) (edits:List Op) :
    let p:=(onlineReplay k cap σ i).1;let n:=nAt k σ (i+1);let f:=p.frozen
    h.Launch k σ f p.baseSize → ∀ age, h.AtAge R p.baseSize age f edits c → edits.length≤p.age+1 →
    (bankKeys c snapshotBank).card+3*(p.queue.edits.length+1)+16≤600*(1+n) ∧
    147+4*f.base.length+7*f.logRev.length+45*(2^Nat.clog 2 f.logRev.length)+7*edits.length+1+3*(p.queue.edits.length+1)+16≤600*(1+n) := by
  intro p n f launch age image issued
  have ctl:=(online_fifo_controller k cap σ (flush k hk σ valid) i hi.le).1
  let B:=backgroundScript k σ (i+1)
  have cb:=(canonical_replay_scripts k σ valid 0 0 (i+1) (by simp) hi).2.1
  have drift:=phase_history_bounds k hk σ B.history B.start B.pivot i cb.schedule cb.activeFrom cb.activeUntil
  have focus:p.baseSize=prefixSize k σ B.start:=ctl.baseSize
  have rel:p.baseSize≤2*n:=focus ▸ drift.2.2.2
  have relAge:p.age<phaseLength p.baseSize:=by rw [ctl.age,ctl.baseSize];exact ctl.beforeEnd
  have old:=launch.drift;have log:=launch.arrivals;have base:=launch.base
  have Q:=queueGrowth k cap σ i
  change p.queue.edits.length≤p.age ∧ p.logRev.length≤p.age at Q
  have pad:=ceiling f.logRev.length
  have peakBound:147+4*f.base.length+7*f.logRev.length+45*(2^Nat.clog 2 f.logRev.length)+7*edits.length+1+3*(p.queue.edits.length+1)+16≤600*(1+n):=by
    simp only [phaseLength] at relAge log old;omega
  refine ⟨?_,peakBound⟩
  let j:=h.spent p.baseSize age
  let orig:=h.atStep j
  let a:=physical w h.swapped
  let updated:=patched a (fun i=>c.cells (snapshotBank,i)) orig
  have same (i:ℕ):c.cells (snapshotBank,i)=updated.mem i:=by
    change c.cells (snapshotBank,i)=(if inSpan a.active a.size i then _ else _)
    split
    · rfl
    · exact image.bank i (by assumption)
  have occupy:=occupancy c snapshotBank updated same
  have hp:=patchBudget c orig edits (a:=a) rfl rfl image.log
  have bound:=launch.peak j (Nat.sub_le _ _)
  have lower:(bankKeys c snapshotBank).card≤147+4*f.base.length+7*f.logRev.length+45*(2^Nat.clog 2 f.logRev.length)+7*edits.length:=by
    have le:=hp.trans (add_le_add bound (le_refl _));change usedCells updated≤_ at le;rw [occupy] at le;exact_mod_cast le
  omega
