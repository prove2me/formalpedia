-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_materialized_snapshot_at_rotation
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:57:49.023076+00:00
-- url     : https://prove2.me/submissions/01041bdd-0265-45c7-a0ae-e4f5b0347f08

import Definitions.hex_1f.hex_da.Def_DynApproxIdx_Main_NativeSnapshotArenas
import Theorems.hex_42.hex_0d.Thm_DynApproxIdx_Main_native_fifo_snapshot_arena_cycle

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO DynApproxIdx.Main.NativeFIFO.SnapshotArenas
private theorem wordsLength (f : List TextScan) : (TextScan.words f).length=2*f.length := by
  induction f with
  | nil => rfl
  | cons x xs ih => change (TextScan.words xs).length+2=2*(xs.length+1); omega


private theorem slotCongr {w a s : ℕ} {c d : Config w} {f : List TextScan} (h : ScanSlot c a s f)
    (mem : ∀ i, inSpan a s i → d.mem i=c.mem i) : ScanSlot d a s f := by
  have fit:=h.fits
  refine ⟨fit,(mem _ (by unfold inSpan; omega)).trans h.count,?_,?_⟩
  · intro j hj; have l:=hj; rw [wordsLength] at l
    exact (mem _ (by unfold inSpan; omega)).trans (h.data _ hj)
  · intro j hj hjs; exact (mem _ (by unfold inSpan; omega)).trans (h.slack _ hj hjs)
private theorem zeroCongr {w a s : ℕ} {c d : Config w} (h : ZeroRange c a s)
    (mem : ∀ i, inSpan a s i → d.mem i=c.mem i) : ZeroRange d a s := by
  intro i hi
  exact (mem _ (by unfold inSpan; omega)).trans (h i hi)

private structure Geometry (w b : ℕ) (a : Layout) : Prop where
  total : 2*b=a.size
  size : 31 ≤ a.size
  lower (j : ℕ) (atBase : j∈[a.previous,a.result,a.frozen,a.active,a.scratch]) : 31 ≤ j
  upper (j : ℕ) (atBase : j∈[a.previous,a.result,a.frozen,a.active,a.scratch]) : j+a.size+4<2^(w-1)
  pr : scanApart a.previous a.size a.result a.size
  pf : scanApart a.previous a.size a.frozen a.size
  pa : scanApart a.previous a.size a.active a.size
  ps : scanApart a.previous a.size a.scratch a.size
  rf : scanApart a.result a.size a.frozen a.size
  ra : scanApart a.result a.size a.active a.size
  rs : scanApart a.result a.size a.scratch a.size
  fa : scanApart a.frozen a.size a.active a.size
  fs : scanApart a.frozen a.size a.scratch a.size
  as' : scanApart a.active a.size a.scratch a.size
private theorem geometry (w : ℕ) (swapped : Bool) (atLeast:11 ≤ w) : Geometry w (2^(w-6)) (physical w swapped) :=by
  let b:=2^(w-6)
  have split : 2*b=2^(w-5):=by rw [show w-5=(w-6)+1 by omega,pow_succ];exact Nat.mul_comm _ _
  have width : 2^(w-1)=16*(2^(w-5)):=by rw [show w-1=(w-5)+4 by omega,pow_add];norm_num;omega
  have large : 64 ≤ 2^(w-5):=Nat.pow_le_pow_right (by decide : 0<2) (show 6 ≤ w-5 by omega)
  cases swapped <;> constructor <;> simp only [physical,Bool.false_eq_true,if_false,if_true,scanApart] <;> intros
  all_goals try simp_all only [List.mem_cons,List.not_mem_nil,or_false]
  all_goals omega
private theorem sameEnd {w : ℕ} (P : Program) (η : ℕ→BitVec w) (c : Config w) (n m : ℕ)
    (first:∀ j<n,jobRunning P (run P η c j)) (stops:IsCompleted P (run P η c n)) (also:IsCompleted P (run P η c m)) : run P η c m=run P η c n:=by
  have le:n ≤ m:=by
    by_contra nf
    obtain ⟨⟨i,fetch⟩,empty⟩:=also
    have on:=first m (by omega)
    simp [jobRunning,fetch,empty] at on
  obtain ⟨a,rfl⟩:=Nat.exists_eq_add_of_le le
  rw [Nat.add_comm n a,run,Function.iterate_add_apply]
  apply Function.iterate_fixed
  obtain ⟨⟨i,fetch⟩,empty⟩:=stops
  change step P η (run P η c n)=run P η c n
  simp only [step,fetch,empty]

theorem solution (worker : FrozenSnapshotSpec) (k w : ℕ) (σ : List Op) (wide:12*widthReq k σ ≤ w)
    (swapped : Bool) (old now : ℕ) (T : List ℕ) (edits initialOpen openNow : List Op)
    (current:2 ≤ now) (drift:old ≤ now+phaseLength old) (before:T.length ≤ old) (arrivals:edits.length ≤ phaseLength old)
    (oldFits:old ≤ maxLen k σ) (η : ℕ→BitVec w) (origin : Config w) (d : BankConfig w) (j : ℕ) :
    let a:=physical w swapped;let text:=edits.foldl (fun x o=>o.apply x) T;let v:=run seededSnapshot η origin j;let z:=workerView d 0
    Seed a origin T edits → Frozen a origin T edits → EditArray origin a.active a.size text.length initialOpen → Confined a origin →
    IsCompleted seededSnapshot v → (∀ i,¬inSpan a.active a.size i → d.cells (snapshotBank,i)=v.mem i) →
    EditArray z a.active a.size text.length openNow →
    Rebuilt a z text ∧ Frozen a.rotate z text openNow ∧ EditArray z a.rotate.active a.size (openNow.foldl TextScan.nextLength text.length) [] ∧ Confined a z :=by
  intro a text v z seed frozen initial confined stopped mem openLog
  obtain ⟨n,_,running,_,done,reconstructed,_,empty,frame,_⟩:=native_fifo_snapshot_arena_cycle worker k w σ wide swapped old now T edits initialOpen current drift before arrivals oldFits η origin seed frozen initial confined
  have eq:v=run seededSnapshot η origin n:=sameEnd seededSnapshot η origin n j running done stopped
  let t:=run seededSnapshot η origin n
  have out (i : ℕ) (hi:¬inSpan a.active a.size i):z.mem i=t.mem i:=by rw [←show v=t from eq];exact mem _ hi
  have large:11 ≤ w:=by
    let u:=widthReq k σ;change 12*u ≤ w at wide
    have bound:maxLen k σ+maxWord σ+3 ≤ 2^u:=Nat.le_pow_clog (by decide : 1<2) _
    have u2:2 ≤ u:=by by_contra nf;interval_cases u <;>norm_num at bound <;>omega
    omega
  have g : Geometry w (2^(w-6)) a:=geometry w swapped large
  have copy (base : ℕ) (apart:scanApart base a.size a.active a.size) (i : ℕ) (inside:inSpan base a.size i):z.mem i=t.mem i:=
    out i (by unfold scanApart inSpan at *;omega)
  obtain ⟨slot,oldClear,fClear,sClear⟩:=reconstructed
  have txt:=slotCongr slot (copy _ g.ra);have p:=zeroCongr oldClear (copy _ g.pa)
  have f:=zeroCongr fClear (copy _ g.fa);have s:=zeroCongr sClear (copy _ g.as'.symm)
  refine ⟨⟨txt,p,f,s⟩,⟨txt,openLog,p,s⟩,⟨by simp,?_,by simpa [Layout.rotate,a] using f⟩,?_⟩
  · intro i f bad;simp [TextScan.editPlans] at bad
  · intro i hi np nr nf na ns;exact (out _ na).trans (frame i hi nr np na nf ns)
