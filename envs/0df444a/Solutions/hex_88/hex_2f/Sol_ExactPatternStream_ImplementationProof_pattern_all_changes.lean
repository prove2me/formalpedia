-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.pattern_all_changes
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:51:47.19295+00:00
-- url     : https://prove2.me/submissions/723cc560-d779-40cb-bfce-029a8b91b840

import Definitions.hex_e0.hex_6e.Def_DynBrooks_Machine
import Definitions.hex_c2.hex_9e.Def_ExactPatternStream_Build
import Definitions.hex_98.hex_87.Def_ExactPatternStream_Candidates
import Definitions.hex_6e.hex_4c.Def_ExactPatternStream_Counters
import Definitions.hex_d9.hex_68.Def_ExactPatternStream_HashFamily
import Definitions.hex_b5.hex_ec.Def_ExactPatternStream_LinearMaps
import Definitions.hex_35.hex_14.Def_ExactPatternStream_Pad
import Definitions.hex_aa.hex_a9.Def_ExactPatternStream_ParseTree
import Definitions.hex_b1.hex_0e.Def_ExactPatternStream_SeededHash
import Definitions.hex_6f.hex_92.Def_ExactPatternStream_StreamRun
import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation
import Definitions.hex_37.hex_0d.Def_ExactPatternStream_Strings
import Init.Data.BitVec.Lemmas
import Init.Data.List.Find
import Init.Data.List.Lemmas
import Init.Data.Nat.Bitwise.Lemmas
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.BitVec
import Mathlib.Data.FinEnum
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Option
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.NumberTheory.Bertrand
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Std.Tactic
import Theorems.hex_77.hex_7f.Thm_ExactPatternStream_ImplementationProof_batch_terminal_probe
import Theorems.hex_20.hex_60.Thm_ExactPatternStream_ImplementationProof_learnPattern_correct
import Theorems.hex_c9.hex_f0.Thm_ExactPatternStream_ImplementationProof_pattern_last_dispatch
import Theorems.hex_1f.hex_a6.Thm_ExactPatternStream_ImplementationProof_public_first_change_state

/- Stage.Run -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

variable {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)

@[simp] theorem run_zero (c : Config w) : run Q ω c 0 = c := rfl

theorem run_succ (c : Config w) (t : ℕ) :
    run Q ω c (t+1) = step Q ω (run Q ω c t) := Function.iterate_succ_apply' _ _ _

theorem run_add (c : Config w) (a b : ℕ) : run Q ω c (a+b) = run Q ω (run Q ω c a) b := by
  rw [Nat.add_comm, run, Function.iterate_add_apply]
  rfl

theorem step_of_completed {c : Config w} (h : IsCompleted Q c) : step Q ω c = c := by
  obtain ⟨⟨a, ha⟩, hin⟩ := h
  simp [step, ha, hin]

theorem run_of_completed {c : Config w} (h : IsCompleted Q c) (t : ℕ) : run Q ω c t = c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ, ih, step_of_completed Q ω h]

theorem completed_unique (c : Config w) {a b : ℕ}
    (ha : IsCompleted Q (run Q ω c a)) (hb : IsCompleted Q (run Q ω c b)) :
    run Q ω c a = run Q ω c b := by
  have h (u v : ℕ) (hu : IsCompleted Q (run Q ω c u)) (huv : u ≤ v) :
      run Q ω c v = run Q ω c u := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le huv
    rw [run_add, run_of_completed Q ω hu]
  rcases le_total a b with hab | hba
  · exact (h a b ha hab).symm
  · exact h b a hb hba

theorem complete_iff (c d : Config w) :
    complete Q ω c = some d ↔ IsCompleted Q d ∧ ∃ t, run Q ω c t = d := by
  classical
  unfold complete
  split
  · rename_i h
    constructor
    · intro he
      have hd := Option.some.inj he
      exact ⟨hd ▸ Nat.find_spec h, Nat.find h, hd⟩
    · rintro ⟨hd,t,ht⟩
      congr 1
      exact (completed_unique Q ω c (Nat.find_spec h) (ht ▸ hd)).trans ht
  · rename_i h
    constructor
    · intro hnone; contradiction
    · rintro ⟨hd,t,ht⟩
      exact (h ⟨t, ht ▸ hd⟩).elim

end ExactPatternStream.MachineProof
end

/- Stage.Assembler -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem Reach.trans {w : ℕ} {Q : Program} {ω : ℕ → BitVec w} {a b c : Config w}
    (h : Reach Q ω a b) (k : Reach Q ω b c) : Reach Q ω a c := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := k
  exact ⟨u+v, run_add Q ω a u v⟩

end ExactPatternStream.MachineProof
end

/- Stage.HierarchySize -/
section
namespace ExactPatternStream.ResidualProof
open ExactPatternStream

theorem trigger_separation {α : Type*} [DecidableEq α]
    {S : List α} {A : List Bool} {u v : α} {c x y : ℕ} (huv : u ≠ v)
    (hx : x ∈ trigOcc S A u c v) (hy : y ∈ trigOcc S A u c v) (hxy : x < y) :
    x + c + 1  ≤  y := by
  simp [trigOcc] at hx hy
  by_contra! h
  obtain ⟨hxl, hxw, _⟩ := hx
  obtain ⟨hyl, hyw, _⟩ := hy
  have h₁ : c < (slice S x (x + c + 1)).length := by simp [slice]; omega
  have he₁ := List.getElem_of_eq hxw h₁
  have hj : x + c - y < c := by omega
  have h₂ : x + c - y < (slice S y (y + c + 1)).length := by simp [slice]; omega
  have he₂ := List.getElem_of_eq hyw h₂
  have hv : S[x + c] = v := by simpa [slice, List.getElem_append] using he₁
  have hu : S[y + (x + c - y)] = u := by simpa [slice, List.getElem_append, hj] using he₂
  have hind : y + (x + c - y) = x + c := by omega
  exact huv (by simpa [hind, hv] using hu.symm)

private theorem lemma92HierarchySize_padCount_le (c d : ℕ) : padCount c d  ≤  c + 1 := by
  unfold padCount
  have ht := Int.emod_lt_of_pos (1 - (d : ℤ)) (show (0 : ℤ) < c + 2 by omega)
  omega

private theorem lemma92HierarchySize_shift_le (c n prev : ℕ) (xs : List ℕ)
    (hs : xs.Pairwise (fun a b => a + c + 1  ≤  b))
    (hb : ∀ x ∈ xs, prev  ≤  x ∧ x + c + 1  ≤  n) : padShift c n prev xs  ≤  n - prev := by
  induction xs generalizing prev with
  | nil => simp [padShift]
  | cons x xs ih =>
    obtain ⟨hprev, hn⟩ := hb x (by simp)
    have hrec := ih (x + c + 1) (List.pairwise_cons.mp hs).2
      (fun y hy => ⟨(List.pairwise_cons.mp hs).1 y hy, (hb y (by simp [hy])).2⟩)
    simp [padShift, hn]
    have := lemma92HierarchySize_padCount_le c (x - prev)
    omega

private theorem lemma92HierarchySize_padRho_end_le {α : Type*} [DecidableEq α]
    (S : List α) (A : List Bool) (u : α) (c : ℕ) (v : α) (huv : u ≠ v) :
    padRho S A u c v S.length  ≤  2 * S.length := by
  let xs := trigOcc S A u c v
  have hinc : xs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hsep : xs.Pairwise (fun a b => a + c + 1  ≤  b) :=
    hinc.imp_of_mem fun h₁ h₂ hlt => trigger_separation huv h₁ h₂ hlt
  have h := lemma92HierarchySize_shift_le c S.length 0 xs hsep (by
    intro x hx
    have := (List.mem_filter.mp hx).1
    simp only [List.mem_range] at this
    omega)
  simp only [Nat.sub_zero] at h
  change S.length + padShift c S.length 0 xs  ≤  2 * S.length
  omega

private theorem lemma92HierarchySize_run_boundary (xs : List Label) (u : Label)
    (h : (xs.takeWhile (· = u)).length < xs.length) :
    xs.getD (xs.takeWhile (· = u)).length default ≠ u := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases ha : a = u
    · simpa [List.takeWhile_cons, ha, List.getD] using ih (by simpa [List.takeWhile_cons, ha] using h)
    · simp [List.takeWhile_cons, ha, List.getD]

theorem trigger_parameters (ls : List Label) (h₁ : ls.length ≠ 1)
    (hstop : runLength ls (ls.getD 1 default) ≠ ls.length - 1) :
    let u := ls.getD 1 default
    let c := runLength ls u
    1  ≤  c ∧ c + 2  ≤  ls.length ∧ u ≠ ls.getD (c + 1) default := by
  cases ls with
  | nil => simp [runLength] at hstop
  | cons a xs =>
    cases xs with
    | nil => simp at h₁
    | cons u ys =>
      let c := ((u :: ys).takeWhile (· = u)).length
      have hc : c  ≤  (u :: ys).length := (List.takeWhile_sublist ..).length_le
      have hc' : c ≠ (u :: ys).length := by simpa [c, runLength, List.getD] using hstop
      have hc'' : c < (u :: ys).length := by omega
      have hu := lemma92HierarchySize_run_boundary (u :: ys) u hc''
      change 1  ≤  c ∧ c + 2  ≤  ys.length + 1 + 1 ∧ u ≠ (u :: ys).getD c default
      exact ⟨by simp [c], by simpa using Nat.add_le_add_right hc'' 1, Ne.symm hu⟩

theorem parent_length (F : GroupHash) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (S : List ParseTree) (A : List Bool) (huv : u ≠ v) :
    (c + 2) * (padGroup F i w u c v S A).2.2.2.2.1.length  ≤  2 * S.length := by
  let r := pad (labels S) A u c v (Label.marker i)
  let ρ := padRho (labels S) A u c v
  let hatS := expand S ρ (ParseTree.padding i w)
  change (c + 2) * ((List.range ((r.2.zip hatS).length / (c + 2))).map _).length  ≤  _
  rw [List.length_map, List.length_range]
  have hzip : (r.2.zip hatS).length  ≤  hatS.length := by simp
  have hlen : hatS.length = ρ S.length := by simp [hatS, expand]
  have hρ := lemma92HierarchySize_padRho_end_le (labels S) A u c v huv
  simp only [labels, List.length_map] at hρ
  calc
    _  ≤  (r.2.zip hatS).length := Nat.mul_div_le _ _
    _  ≤  hatS.length := hzip
    _ = ρ S.length := hlen
    _  ≤  2 * S.length := hρ

theorem buildFrom_ne_nil (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    buildFrom F fuel i w P AP T AT RP RT sP sT ≠ [] := by
  cases fuel with
  | zero => simp [buildFrom]
  | succ fuel => simp only [buildFrom]; split_ifs <;> exact List.cons_ne_nil _ _

end ExactPatternStream.ResidualProof
end

/- Stage.ResourceBounds -/
section
namespace ExactPatternStream.MainProof
open ExactPatternStream

theorem ell_pos (n : ℕ) : 1 ≤ ell n := le_max_left _ _

theorem lt_pow_ell (n : ℕ) : n < 2^ell n := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (n+1)
  exact h.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

end ExactPatternStream.MainProof
end

/- Stage.StraightLine -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem inline_append (pre Q next : Program) (i : ℕ) (hi : i< Q.length) :
    (pre++Q++next)[pre.length+i]?=Q[i]? := by
  rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

end ExactPatternStream.MachineProof
end

/- Stage.InlineBoundary -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem atBoundary_append (pre Q post : Program) (s : ℕ) (hs : s≤ Q.length) :
    AtBoundary (pre ++ (Q.take s).map (offsetInstr pre.length) ++ post) Q pre.length s := by
  intro i hi
  rw [inline_append pre _ post i (by simpa [List.length_take,Nat.min_eq_left hs] using hi)]
  simp [hi]

end ExactPatternStream.MachineProof
end

/- Stage.PromotionStateLayout -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof HashProof SeedRow

theorem PausedPromotionSource.frame {w g base : ℕ} {a b : Config w} {s : Packed}
    (h : PausedPromotionSource a g base s)
    (same : ∀ r,r=202 ∨ r=203 ∨ r=205 ∨ 512≤ r → b.mem r=a.mem r) :
    PausedPromotionSource b g base s := by
  constructor
  · rw [same 202 (by simp),h.addr]
  · rw [same 203 (by simp),h.free]
  · rw [same 205 (by simp),h.active]
  · intro r lo hi
    rw [same r (by simp [lo]),h.memory r lo hi]

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineGroup -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream.CompletenessProof

variable {α β δ L : Type*}

namespace LevelEvent

@[simp] theorem leaves_cons_leaf (x : L) (xs : List (LevelEvent L α)) :
    (leaf x::xs).filterMap leaf? = x::xs.filterMap leaf? := rfl
@[simp] theorem leaves_cons_done (a : α) (xs : List (LevelEvent L α)) :
    (done a::xs).filterMap leaf? = xs.filterMap leaf? := rfl
@[simp] theorem done_cons_leaf (x : L) (xs : List (LevelEvent L α)) :
    (leaf x::xs).filterMap done? = xs.filterMap done? := rfl
@[simp] theorem done_cons_done (a : α) (xs : List (LevelEvent L α)) :
    (done a::xs).filterMap done? = a::xs.filterMap done? := rfl
end LevelEvent

theorem groupFeed_append (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β)
    (r : ℕ) (d : δ) (P X : List (LevelEvent L α)) :
    let p := groupFeed c init step finish r d P
    let x := groupFeed c init step finish p.2.1 p.2.2 X
    groupFeed c init step finish r d (P++X) = (p.1++x.1,x.2) := by
  induction P generalizing r d with
  | nil => simp [groupFeed]
  | cons e P ih =>
    cases e with
    | leaf a => simp [groupFeed,ih]
    | done a => cases r <;> simp [groupFeed,ih]

theorem groupFeed_completions (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β)
    (r : ℕ) (d : δ) (es : List (LevelEvent L α)) :
    let p := groupFeed c init step finish r d es
    (p.1.filterMap LevelEvent.done?, p.2) =
      groupLabels c init step finish r d (es.filterMap LevelEvent.done?) := by
  induction es generalizing r d with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | leaf x => simpa [groupFeed,LevelEvent.done?] using ih r d
    | done a =>
      cases r with
      | succ r => simpa [groupFeed,groupLabels,LevelEvent.done?] using ih r (step d a)
      | zero =>
        have h := ih (c+1) init
        simp only [groupFeed,groupLabels,List.filterMap_cons,LevelEvent.done?]
        rw [←h]

end ExactPatternStream.ImplementationProof
end

/- Stage.ProjectionJobScanCode -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem job_scan_append (pre post : Program) (hit miss : ℕ) :
    JobScanAt (pre++jobScanCode pre.length hit miss++post) pre.length hit miss := by
  let a:=stackPadTest miss
  let b:=jobTagArgs.map Assignment.instr
  let c:=getFieldCode
  let d:=slotDispatchCode (pre.length+32)
  let e : Program := [.bor 20 30 30,.jmp hit,.sub 30 30 23,.jmp pre.length]
  have al : a.length=4 := rfl
  have bl : b.length=5 := rfl
  have cl : c.length=16 := rfl
  have dl : d.length=5 := rfl
  have tail (j : ℕ) (small : j<4) : (pre++jobScanCode pre.length hit miss++post)[pre.length+30+j]?=e[j]? := by
    have atEnd:=inline_append (pre++a++b++c++d) e post j (show j< e.length from small)
    rw [List.length_append,List.length_append,List.length_append,List.length_append,al,bl,cl,dl] at atEnd
    simpa only [jobScanCode,a,b,c,d,e,List.append_assoc] using atEnd
  constructor
  · intro j h
    simpa only [jobScanCode,a,b,c,d,e,List.append_assoc] using
      inline_append pre a (b++c++d++e++post) j (al ▸ h)
  · intro j h
    have a2:=inline_append (pre++a) b (c++d++e++post) j (bl ▸ h)
    rw [List.length_append,al] at a2
    simpa only [jobScanCode,a,b,c,d,e,List.append_assoc,List.getElem?_map] using a2
  · intro j h
    have a3:=inline_append (pre++a++b) c (d++e++post) j (cl ▸ h)
    rw [List.length_append,List.length_append,al,bl] at a3
    simpa only [jobScanCode,a,b,c,d,e,List.append_assoc] using a3
  · intro j h
    have a4:=inline_append (pre++a++b++c) d (e++post) j (dl ▸ h)
    rw [List.length_append,List.length_append,List.length_append,al,bl,cl] at a4
    simpa only [jobScanCode,a,b,c,d,e,List.append_assoc] using a4
  · exact tail 0 (by decide)
  · exact tail 1 (by decide)
  · exact tail 2 (by decide)
  · exact tail 3 (by decide)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobSearchABI -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

private theorem lemma92ProjectionJobSearchABI_job_search_exit_append (pre post : Program) (dst : ℕ) :
    JobSearchExitAt (pre++jobSearchExit dst++post) pre.length dst := by
  let a:=jobSearchRestore.map Assignment.instr
  have al : a.length=2 := rfl
  constructor
  · intro j h
    simpa only [jobSearchExit,a,List.append_assoc,List.getElem?_map] using
      inline_append pre a ([.jmp dst]++post) j (al ▸ h)
  · have j:=inline_append (pre++a) [.jmp dst] post 0 (by change 0<1; decide)
    rw [List.length_append,al,Nat.add_zero,show ([.jmp dst]:Program)[0]?=some (.jmp dst) from rfl] at j
    simpa only [jobSearchExit,a,List.append_assoc] using j

theorem job_search_append (pre post : Program) (hit miss : ℕ) :
    JobSearchAt (pre++jobSearchCode pre.length hit miss++post) pre.length hit miss := by
  let a:=jobSearchEnter.map Assignment.instr
  let b:=jobScanCode (pre.length+6) (pre.length+40) (pre.length+43)
  let c:=jobSearchExit hit
  let d:=jobSearchExit miss
  have al : a.length=6 := rfl
  have bl : b.length=34 := rfl
  have cl : c.length=3 := rfl
  constructor
  · intro j h
    simpa only [jobSearchCode,a,b,c,d,List.append_assoc,List.getElem?_map] using
      inline_append pre a (b++c++d++post) j (al ▸ h)
  · have atScan:=job_scan_append (pre++a) (c++d++post) (pre.length+40) (pre.length+43)
    rw [List.length_append,al] at atScan
    simpa only [jobSearchCode,a,b,c,d,List.append_assoc] using atScan
  · have found:=lemma92ProjectionJobSearchABI_job_search_exit_append (pre++a++b) (d++post) hit
    rw [List.length_append,List.length_append,al,bl] at found
    simpa only [jobSearchCode,a,b,c,d,List.append_assoc] using found
  · have empty:=lemma92ProjectionJobSearchABI_job_search_exit_append (pre++a++b++c) post miss
    rw [List.length_append,List.length_append,List.length_append,al,bl,cl] at empty
    simpa only [jobSearchCode,a,b,c,d,List.append_assoc] using empty

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobPopWrite -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem job_pop_write_append (pre post : Program) :
    JobPopWriteAt (pre++jobPopWriteCode++post) pre.length := by
  let args:=jobPopStoreOps.map Assignment.instr
  have pl : popJobCode.length=13 := rfl
  have al : args.length=6 := rfl
  constructor
  · intro j h
    simpa only [jobPopWriteCode,args,List.append_assoc] using
      inline_append pre popJobCode (args++putFieldCode++post) j (pl ▸ h)
  · intro j h
    have pos:=inline_append (pre++popJobCode) args (putFieldCode++post) j (al ▸ h)
    rw [List.length_append,pl] at pos
    simpa only [jobPopWriteCode,args,List.append_assoc,List.getElem?_map] using pos
  · intro j h
    have pos:=inline_append (pre++popJobCode++args) putFieldCode post j h
    rw [List.length_append,List.length_append,pl,al] at pos
    simpa only [jobPopWriteCode,args,List.append_assoc] using pos

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobBankPop -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem job_bank_pop_append (pre post : Program) :
    JobBankPopAt (pre++jobBankPopCode++post) pre.length := by
  let ops:=jobBankAddressOps.map Assignment.instr
  have al : ops.length=4 := rfl
  have gl : getFieldCode.length=16 := rfl
  constructor
  · intro j h
    simpa only [jobBankPopCode,ops,List.append_assoc,List.getElem?_map] using
      inline_append pre ops (getFieldCode++jobPopWriteCode++post) j (al ▸ h)
  · intro j h
    have atRead := inline_append (pre++ops) getFieldCode (jobPopWriteCode++post) j (gl ▸ h)
    rw [List.length_append,al] at atRead
    simpa only [jobBankPopCode,ops,List.append_assoc] using atRead
  · have finish := job_pop_write_append (pre++ops++getFieldCode) post
    rw [List.length_append,List.length_append,al,gl] at finish
    simpa only [jobBankPopCode,ops,List.append_assoc] using finish

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobDispatchRAM -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem job_dispatch_append (pre post : Program) (empty : ℕ) :
    JobDispatchAt (pre++jobDispatchCode pre.length empty++post) pre.length empty := by
  let s:=jobSearchCode pre.length (pre.length+46) empty
  have sl : s.length=46 := rfl
  constructor
  · simpa only [jobDispatchCode,List.append_assoc] using job_search_append pre (jobBankPopCode++post) (pre.length+46) empty
  · have loc:=job_bank_pop_append (pre++s) post
    rw [List.length_append,sl] at loc
    simpa only [s,jobDispatchCode,List.append_assoc] using loc

end ExactPatternStream.HashProof
end

/- Stage.ClogRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem signed_compare {w : ℕ} (x y : BitVec w)
    (hx : 2*x.toNat<2^w) (hy : 2*y.toNat<2^w) :
    (x-y).msb=decide (x.toNat< y.toNat) := by
  by_cases lt : x.toNat< y.toNat
  · rw [decide_eq_true lt,BitVec.msb_eq_true_iff_two_mul_ge,BitVec.toNat_sub,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [decide_eq_false lt,BitVec.msb_eq_false_iff_two_mul_lt,
      BitVec.toNat_sub_of_not_usubOverflow (by simpa [BitVec.usubOverflow] using lt)]
    omega

end ExactPatternStream.MachineProof
end

/- Stage.ProjectionJobTerminal -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof

theorem job_terminal_append (pre post : Program) (frame scan : ℕ) :
    JobTerminalAt (pre++jobTerminalCode frame scan++post) pre.length frame scan := by
  let a : Program := [.sub 35 34 17,.bltz 35 frame]
  let b := jobTerminalOps.map Assignment.instr
  have al : a.length=2 := rfl
  have bl : b.length=5 := rfl
  have start (j : ℕ) (h : j<2) :
      (pre++jobTerminalCode frame scan++post)[pre.length+j]?=a[j]? := by
    simpa only [jobTerminalCode,a,b,List.append_assoc] using inline_append pre a (b++([.jmp scan]++post)) j (al ▸ h)
  constructor
  · simpa only [a,Nat.add_zero,List.getElem?_cons_zero] using start 0 (by decide)
  · exact start 1 (by decide)
  · intro j h
    have atOp:=inline_append (pre++a) b ([.jmp scan]++post) j (bl ▸ h)
    rw [List.length_append,al] at atOp
    simpa only [jobTerminalCode,a,b,List.append_assoc,List.getElem?_map] using atOp
  · have atJ:=inline_append (pre++a++b) [.jmp scan] post 0 (by change 0<1; decide)
    rw [List.length_append,List.length_append,al,bl,Nat.add_zero,show ([.jmp scan]:Program)[0]?=some (.jmp scan) from rfl] at atJ
    simpa only [jobTerminalCode,a,b,List.append_assoc] using atJ

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobHead -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem job_kernel_head_append (pre post : Program) (frame empty : ℕ) :
    JobKernelHeadAt (pre++jobKernelHead pre.length frame empty++post) pre.length frame empty := by
  let a:=jobDispatchCode pre.length empty
  have al : a.length=111 := rfl
  constructor
  · simpa only [jobKernelHead,List.append_assoc] using job_dispatch_append pre (jobTerminalCode frame pre.length++post) empty
  · have t:=job_terminal_append (pre++a) post frame pre.length
    rw [List.length_append,al] at t
    simpa only [a,jobKernelHead,List.append_assoc] using t

end ExactPatternStream.HashProof
end

/- Stage.ProjectionInteriorReturn -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem frame_tail_append (pre post : Program) (scan : ℕ) :
    JobFrameTailAt (pre++frameTailCode pre.length scan++post) pre.length scan := by
  let a:=frameTagOps.map Assignment.instr
  let b : Program := [.bltz 35 (pre.length+4),.jmp (pre.length+43)]
  let e:=jobChildrenArgs.map Assignment.instr
  let f:=putFieldCode
  let g:=frameResumeOps.map Assignment.instr
  let h : Program := [.jmp scan]
  have atBlock (x y z : Program) (eqn : x++y++z=frameTailCode pre.length scan)
      (j : ℕ) (hj : j < y.length) :
      (pre++frameTailCode pre.length scan++post)[pre.length+x.length+j]?=y[j]? := by
    have hh:=inline_append (pre++x) y (z++post) j hj
    simpa only [←eqn,List.length_append,List.append_assoc] using hh
  have atA:=atBlock [] a (b++e++f++g++h) (by simp [frameTailCode,jobChildrenCode,a,b,e,f,g,h,List.append_assoc])
  have atB:=atBlock a b (e++f++g++h) (by simp [frameTailCode,jobChildrenCode,a,b,e,f,g,h,List.append_assoc])
  have atE:=atBlock (a++b) e (f++g++h) (by simp [frameTailCode,jobChildrenCode,a,b,e,f,g,h,List.append_assoc])
  have atF:=atBlock (a++b++e) f (g++h) (by simp [frameTailCode,jobChildrenCode,a,b,e,f,g,h,List.append_assoc])
  have atG:=atBlock (a++b++e++f) g h (by simp [frameTailCode,jobChildrenCode,a,b,e,f,g,h,List.append_assoc])
  have atH:=atBlock (a++b++e++f++g) h [] (by simp [frameTailCode,jobChildrenCode,a,b,e,f,g,h,List.append_assoc])
  have a0 : ([]:Program).length=0 := rfl
  have ab : (a++b).length=4 := rfl
  have abef : (a++b++e++f).length=43 := rfl
  exact ⟨fun j hj=> by simpa only [a0,Nat.add_zero,a,List.getElem?_map] using atA j hj,
    atB 0 (by change 0 < 2; decide),atB 1 (by change 1 < 2; decide),
    fun j hj=> by simpa only [ab,e,List.getElem?_map] using atE j hj,fun j hj=> atF j hj,
    fun j hj=> by simpa only [abef,g,List.getElem?_map] using atG j hj,atH 0 (by change 0 < 1; decide)⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFrameCall -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem frame_call_append (pre post : Program) :
    FrameCallAt (pre++frameCallCode pre.length++post) pre.length := by
  let args := projectionFrameArgs.map Assignment.instr
  have len : args.length=15 := rfl
  constructor
  · intro j h
    have a := inline_append pre args (packedRoundUpdateCode.map (offsetInstr (pre.length+15))++post) j
      (by simpa [args] using h)
    simpa only [frameCallCode,args,List.append_assoc,List.getElem?_map] using a
  · have k := atBoundary_append (pre++args) packedRoundUpdateCode post packedRoundUpdateCode.length le_rfl
    simpa only [List.length_append,len,args,frameCallCode,List.take_length,List.append_assoc] using k

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobStart -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem job_start_append (pre post : Program) (scan : ℕ) :
    JobStartAt (pre++jobStartCode scan++post) pre.length scan := by
  let a:=jobStartOps.map Assignment.instr
  let b:=putFieldCode
  let tail : Program := [.bor 12 19 19,.jmp scan]
  have al : a.length=9 := rfl
  have bl : b.length=26 := rfl
  have atEnd (j : ℕ) (h : j<2) : (pre++jobStartCode scan++post)[pre.length+35+j]?=tail[j]? := by
    have atJ:=inline_append (pre++a++b) tail post j (show j< tail.length from h)
    rw [List.length_append,List.length_append,al,bl] at atJ
    simpa only [a,b,tail,jobStartCode,List.append_assoc] using atJ
  constructor
  · intro j h
    simpa only [a,b,tail,jobStartCode,List.append_assoc,List.getElem?_map] using
      inline_append pre a (b++(tail++post)) j (al ▸ h)
  · intro j h
    have pos:=inline_append (pre++a) b (tail++post) j (bl ▸ h)
    rw [List.length_append,al] at pos
    simpa only [a,b,tail,jobStartCode,List.append_assoc] using pos
  · exact atEnd 0 (by decide)
  · exact atEnd 1 (by decide)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionPushRAM -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem projection_push_append (pre post : Program) (done : ℕ) :
    ProjectionPushAt (pre++projectionPushCode pre.length done++post) pre.length done := by
  let a:=jobStartCode (pre.length+37)
  let b:=jobKernelHead (pre.length+37) (pre.length+156) done
  let c:=frameCallCode (pre.length+156)
  let e:=frameTailCode (pre.length+272) (pre.length+37)
  have al : a.length=37 := rfl
  have bl : b.length=119 := rfl
  have cl : c.length=116 := rfl
  have ab : (pre++a++b).length=pre.length+156 := by rw [List.length_append,List.length_append,al,bl]
  have abc : (pre++a++b++c).length=pre.length+272 := by rw [List.length_append,ab,cl]
  constructor
  · simpa only [projectionPushCode,a,b,c,e,List.append_assoc] using job_start_append pre (b++(c++(e++post))) (pre.length+37)
  · have h:=job_kernel_head_append (pre++a) (c++(e++post)) (pre.length+156) done
    rw [List.length_append,al] at h
    simpa only [projectionPushCode,a,b,c,e,List.append_assoc] using h
  · have f:=frame_call_append (pre++a++b) (e++post)
    rw [ab] at f
    simpa only [projectionPushCode,a,b,c,e,List.append_assoc] using f
  · have tail:=frame_tail_append (pre++a++b++c) post (pre.length+37)
    rw [abc] at tail
    simpa only [projectionPushCode,a,b,c,e,List.append_assoc] using tail

end ExactPatternStream.HashProof
end

/- Stage.ProjectionParserRoute -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem projection_bit_append (pre post : Program) (done : ℕ) :
    ProjectionBitAt (pre++projectionBitCode pre.length done++post) pre.length done := by
  let a:=projectionBitOps.map Assignment.instr
  let b : Program := [.bltz 55 done]
  let e:=projectionBitEmitOps.map Assignment.instr
  let f:=projectionPushCode (pre.length+10) done
  have al : a.length=6 := rfl
  have bl : b.length=1 := rfl
  have el : e.length=3 := rfl
  constructor
  · intro j hj
    simpa only [projectionBitCode,a,b,e,f,List.append_assoc,List.getElem?_map] using
      inline_append pre a (b++e++f++post) j (al ▸ hj)
  · have h:=inline_append (pre++a) b (e++f++post) 0 (show 0 < b.length by change 0 < 1; decide)
    rw [List.length_append,al,Nat.add_zero] at h
    simpa only [projectionBitCode,a,b,e,f,List.append_assoc,List.getElem?_cons_zero] using h
  · intro j hj
    have h:=inline_append (pre++a++b) e (f++post) j (el ▸ hj)
    rw [List.length_append,List.length_append,al,bl] at h
    simpa only [projectionBitCode,a,b,e,f,List.append_assoc,List.getElem?_map] using h
  · have h:=projection_push_append (pre++a++b++e) post done
    rw [List.length_append,List.length_append,List.length_append,al,bl,el] at h
    simpa only [projectionBitCode,a,b,e,f,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionLabelPause -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem pause_label_append (pre post : Program) : PauseLabelAt (pre++pauseLabelCode++post) pre.length := by
  let a:=pauseLabelArgs.map Assignment.instr
  let b:=putFieldCode
  let e:Program:=[.bor 12 19 19]
  have al : a.length=14 := rfl
  have bl : b.length=26 := rfl
  constructor
  · intro j hj
    simpa only [a,b,e,pauseLabelCode,List.append_assoc,List.getElem?_map] using
      inline_append pre a (b++(e++post)) j (al ▸ hj)
  · intro j hj
    have h:=inline_append (pre++a) b (e++post) j (bl ▸ hj)
    rw [List.length_append,al] at h
    simpa only [pauseLabelCode,a,b,e,List.append_assoc] using h
  · have h:=inline_append (pre++a++b) e post 0 (show 0 < e.length by decide)
    rw [List.length_append,List.length_append,al,bl,Nat.add_zero] at h
    simpa only [pauseLabelCode,a,b,e,List.append_assoc,Nat.add_assoc,List.getElem?_cons_zero] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionLabelResume -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem resume_label_append (pre post : Program) : ResumeLabelAt (pre++resumeLabelCode++post) pre.length := by
  let a:=resumeLabelArgs.map Assignment.instr
  let b:=getFieldCode
  let e:=resumeLabelDecode.map Assignment.instr
  have al : a.length=9 := rfl
  have bl : b.length=16 := rfl
  constructor
  · intro j hj
    simpa only [resumeLabelCode,a,b,e,List.append_assoc,List.getElem?_map] using inline_append pre a (b++e++post) j (al ▸ hj)
  · intro j hj
    have h:=inline_append (pre++a) b (e++post) j (bl ▸ hj)
    rw [List.length_append,al] at h
    simpa only [resumeLabelCode,a,b,e,List.append_assoc] using h
  · intro j hj
    have h:=inline_append (pre++a++b) e post j (show j < e.length from hj)
    rw [List.length_append,List.length_append,al,bl] at h
    simpa only [resumeLabelCode,a,b,e,List.append_assoc,List.getElem?_map] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionWordLoop -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem projection_word_append (pre post : Program) (done : ℕ) :
    ProjectionWordAt (pre++projectionWordCode pre.length done++post) pre.length done := by
  let a:=projectionWordCount.map Assignment.instr
  let b : Program := [.bltz 54 done]
  let e:=projectionWordSelect.map Assignment.instr
  let f:=projectionBitCode (pre.length+6) pre.length
  have al : a.length=2 := rfl
  have bl : b.length=1 := rfl
  have el : e.length=3 := rfl
  constructor
  · intro j hj
    simpa only [projectionWordCode,a,b,e,f,List.append_assoc,List.getElem?_map] using
      inline_append pre a (b++e++f++post) j (al ▸ hj)
  · have h:=inline_append (pre++a) b (e++f++post) 0 (show 0 < b.length by change 0 < 1; decide)
    rw [List.length_append,al,Nat.add_zero] at h
    simpa only [projectionWordCode,a,b,e,f,List.append_assoc,List.getElem?_cons_zero] using h
  · intro j hj
    have h:=inline_append (pre++a++b) e (f++post) j (el ▸ hj)
    rw [List.length_append,List.length_append,al,bl] at h
    simpa only [projectionWordCode,a,b,e,f,List.append_assoc,List.getElem?_map] using h
  · have h:=projection_bit_append (pre++a++b++e) post pre.length
    rw [List.length_append,List.length_append,List.length_append,al,bl,el] at h
    simpa only [projectionWordCode,a,b,e,f,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionCallbackContinue -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM SoundProof

set_option maxRecDepth 4096 in
theorem projection_callback_continue_append (pre post : Program) :
    ProjectionCallbackContinueAt (pre++projectionCallbackContinueCode pre.length++post) pre.length := by
  let w:=projectionWordCode (pre.length+34) (pre.length+373)
  have rl : resumeLabelCode.length=34 := rfl
  have wl : w.length=339 := rfl
  constructor
  · simpa only [projectionCallbackContinueCode,List.append_assoc] using resume_label_append pre (w++pauseLabelCode++post)
  · have h:=projection_word_append (pre++resumeLabelCode) (pauseLabelCode++post) (pre.length+373)
    rw [List.length_append,rl] at h
    simpa only [projectionCallbackContinueCode,List.append_assoc] using h
  · have h:=pause_label_append (pre++resumeLabelCode++w) post
    rw [List.length_append,List.length_append,rl,wl,show pre.length+34+339=pre.length+373 by omega] at h
    simpa only [w,projectionCallbackContinueCode,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFlushTransfer -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem flush_transfer_append (pre post : Program) :
    FlushTransferAt (pre++flushTransferCode++post) pre.length := by
  constructor <;> first
  | intro j hj
    have h:=inline_append pre flushTransferCode post
    first
    | simpa [flushTransferCode,List.getElem?_append_left (show j < (flushLoadArgs.map Assignment.instr).length from hj),
        List.getElem?_map] using h j (show j < flushTransferCode.length by change j < 62; omega)
    | simpa only [flushTransferCode,List.append_assoc,Nat.add_assoc,
        List.getElem?_append_right (show (flushLoadArgs.map Assignment.instr).length ≤ 4+j by change 4 ≤ 4+j; omega),
        show (flushLoadArgs.map Assignment.instr).length=4 from rfl,Nat.add_sub_cancel_left,
        List.getElem?_append_left (show j < getFieldCode.length from hj)] using
        h (4+j) (show 4+j < flushTransferCode.length by change 4+j < 62; omega)
    | have A : (pre++flushLoadArgs.map Assignment.instr++getFieldCode).length=pre.length+20 := by simp only [List.length_append]; rfl
      have B:=inline_append (pre++flushLoadArgs.map Assignment.instr++getFieldCode) (flushMoveOps.map Assignment.instr)
        (putFieldCode++([.bor 12 19 19]++post)) j (show j < (flushMoveOps.map Assignment.instr).length from hj)
      rw [A] at B
      simpa only [flushTransferCode,List.append_assoc,List.getElem?_map] using B
    | have A : (pre++flushLoadArgs.map Assignment.instr++getFieldCode++flushMoveOps.map Assignment.instr).length=pre.length+35 := by simp only [List.length_append]; rfl
      have B:=inline_append (pre++flushLoadArgs.map Assignment.instr++getFieldCode++flushMoveOps.map Assignment.instr)
        putFieldCode ([.bor 12 19 19]++post) j (show j < putFieldCode.length from hj)
      rw [A] at B
      simpa only [flushTransferCode,List.append_assoc] using B
  | have A : (pre++flushLoadArgs.map Assignment.instr++getFieldCode++flushMoveOps.map Assignment.instr++putFieldCode).length=pre.length+61 := by simp only [List.length_append]; rfl
    have B:=inline_append (pre++flushLoadArgs.map Assignment.instr++getFieldCode++flushMoveOps.map Assignment.instr++putFieldCode)
      [.bor 12 19 19] post 0 (by decide)
    rw [A] at B
    simpa only [flushTransferCode,List.append_assoc,Nat.add_zero,List.getElem?_cons_zero] using B

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFlushLoop -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem flush_projection_append (pre post : Program) (done : Nat) :
    FlushProjectionAt (pre++flushProjectionCode pre.length done++post) pre.length done := by
  let a:=flushGuardOps.map Assignment.instr
  let b : Program:=[.bltz 10 done]
  let c:=flushTransferCode
  let d:=jobKernelHead (pre.length+65) (pre.length+184) pre.length
  let e:=frameCallCode (pre.length+184)
  let f:=frameTailCode (pre.length+300) (pre.length+65)
  have al : a.length=2 := rfl
  have bl : b.length=1 := rfl
  have cl : c.length=62 := rfl
  have dl : d.length=119 := rfl
  have el : e.length=116 := rfl
  have ab : (pre++a++b).length=pre.length+3 := by rw [List.length_append,List.length_append,al,bl]
  have abc : (pre++a++b++c).length=pre.length+65 := by rw [List.length_append,ab,cl]
  have abcd : (pre++a++b++c++d).length=pre.length+184 := by rw [List.length_append,abc,dl]
  have abcde : (pre++a++b++c++d++e).length=pre.length+300 := by rw [List.length_append,abcd,el]
  constructor
  · intro j hj
    simpa only [flushProjectionCode,a,b,c,d,e,f,List.append_assoc,List.getElem?_map] using
      inline_append pre a (b++c++d++e++f++post) j (show j < a.length from hj)
  · have h:=inline_append (pre++a) b (c++d++e++f++post) 0 (show 0 < b.length from Nat.zero_lt_succ 0)
    rw [List.length_append,al,Nat.add_zero] at h
    simpa only [flushProjectionCode,a,b,c,d,e,f,List.append_assoc,List.getElem?_cons_zero] using h
  · have h:=flush_transfer_append (pre++a++b) (d++e++f++post)
    rw [ab] at h
    simpa only [flushProjectionCode,a,b,c,d,e,f,List.append_assoc] using h
  · have h:=job_kernel_head_append (pre++a++b++c) (e++f++post) (pre.length+184) pre.length
    rw [abc] at h
    simpa only [flushProjectionCode,a,b,c,d,e,f,List.append_assoc] using h
  · have h:=frame_call_append (pre++a++b++c++d) (f++post)
    rw [abcd] at h
    simpa only [flushProjectionCode,a,b,c,d,e,f,List.append_assoc] using h
  · have h:=frame_tail_append (pre++a++b++c++d++e) post (pre.length+65)
    rw [abcde] at h
    simpa only [flushProjectionCode,a,b,c,d,e,f,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionHeapHashEnd -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof

theorem heap_hash_end_append (pre post : Program) :
    HeapHashEndAt (pre++heapHashEndCode++post) pre.length := by
  constructor
  · intro j hj
    have left : j < heapHashEndCode.length := by change j < 12; omega
    rw [List.getElem?_append_left (by simp [left]),List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    rw [heapHashEndCode,List.getElem?_map,List.getElem?_append_left hj]
  · intro j hj
    have left : 5+j < heapHashEndCode.length := by change 5+j < 12; omega
    rw [Nat.add_assoc,List.getElem?_append_left (by simp [left]),List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    rw [heapHashEndCode,List.getElem?_map,List.getElem?_append_right (show heapHashEndArgs.length ≤ 5+j by change 5 ≤ 5+j; omega)]
    simp [heapHashEndArgs]

end ExactPatternStream.HashProof
end

/- Stage.ProjectionParserPadding -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem projection_pad_append (pre post : Program) (done : ℕ) :
    ProjectionPadAt (pre++projectionPadCode pre.length done++post) pre.length done := by
  let a:=projectionPadOps.map Assignment.instr
  have al : a.length=5 := rfl
  constructor
  · intro j hj
    simpa only [a,projectionPadCode,List.append_assoc,List.getElem?_map] using
      inline_append pre a (projectionWordCode (pre.length+5) done++post) j (al ▸ hj)
  · have h:=projection_word_append (pre++a) post done
    rw [List.length_append,al] at h
    simpa only [projectionPadCode,a,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionParsedHashReturn -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

set_option maxRecDepth 4096 in
theorem projection_hash_return_append (pre post : Program) :
    ProjectionHashReturnAt (pre++projectionHashReturnCode pre.length++post) pre.length := by
  let a:=projectionPadCode pre.length (pre.length+344)
  let b:=flushProjectionCode (pre.length+344) (pre.length+695)
  let c:=heapHashEndCode
  have al : a.length=344 := rfl
  have bl : b.length=351 := rfl
  have ab : (pre++a++b).length=pre.length+695 := by rw [List.length_append,List.length_append,al,bl]
  constructor
  · simpa only [projectionHashReturnCode,a,b,c,List.append_assoc] using
      projection_pad_append pre (b++c++post) (pre.length+344)
  · have h:=flush_projection_append (pre++a) (c++post) (pre.length+695)
    rw [List.length_append,al] at h
    simpa only [projectionHashReturnCode,a,b,c,List.append_assoc] using h
  · have h:=heap_hash_end_append (pre++a++b) post
    rw [ab] at h
    simpa only [projectionHashReturnCode,a,b,c,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionLabelReturn -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof SoundProof PackedRAM

set_option maxRecDepth 4096 in
theorem projection_last_label_append (pre post : Program) :
    ProjectionLastLabelAt (pre++projectionLastLabelCode pre.length++post) pre.length := by
  let a:=projectionWordCode pre.length (pre.length+339)
  let b:=projectionHashReturnCode (pre.length+339)
  have al : a.length=339 := rfl
  constructor
  · simpa only [projectionLastLabelCode,a,b,List.append_assoc] using
      projection_word_append pre (b++post) (pre.length+339)
  · have h:=projection_hash_return_append (pre++a) post
    rw [List.length_append,al] at h
    simpa only [projectionLastLabelCode,a,b,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionCallbackHashReturn -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof SoundProof PackedRAM

theorem projection_callback_end_append (pre post : Program) :
    ProjectionCallbackEndAt (pre++projectionCallbackEndCode pre.length++post) pre.length := by
  have len : resumeLabelCode.length=34 := rfl
  constructor
  · simpa only [projectionCallbackEndCode,List.append_assoc] using
      resume_label_append pre (projectionLastLabelCode (pre.length+34)++post)
  · have site:=projection_last_label_append (pre++resumeLabelCode) post
    rw [List.length_append,len] at site
    simpa only [projectionCallbackEndCode,List.append_assoc] using site

end ExactPatternStream.HashProof
end

/- Stage.FirstLearnedGroupDispatch -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof

set_option maxRecDepth 8192 in
theorem replay_group_append (pre post : Program) :
    ReplayGroupAt (pre++replayGroupCode pre.length++post) pre.length := by
  let a:=replayDispatchOps.map Assignment.instr
  let b:Program:=[.bltz 59 (pre.length+424)]
  let m:=projectionCallbackContinueCode (pre.length+9)
  let j:Program:=[.jmp pre.length]
  let z:=projectionCallbackEndCode (pre.length+424)
  have al:a.length=8 := rfl
  have ml:m.length=414 := rfl
  have atB:(pre++a).length=pre.length+8 := by rw [List.length_append,al]
  have atM:(pre++a++b).length=pre.length+9 := by rw [List.length_append,atB];rfl
  have atJ:(pre++a++b++m).length=pre.length+423 := by rw [List.length_append,atM,ml]
  have atZ:(pre++a++b++m++j).length=pre.length+424 := by rw [List.length_append,atJ];rfl
  constructor
  · intro i hi
    have h:=inline_append pre a (b++m++j++z++post) i (al ▸ hi)
    simpa only [a,replayGroupCode,List.append_assoc,List.getElem?_map] using h
  · have h:=inline_append (pre++a) b (m++j++z++post) 0 (by change 0 < 1;decide)
    rw [atB,Nat.add_zero] at h
    simpa only [b,replayGroupCode,List.append_assoc,List.getElem?_cons_zero] using h
  · have h:=projection_callback_continue_append (pre++a++b) (j++z++post)
    rw [atM] at h
    simpa only [replayGroupCode,List.append_assoc] using h
  · have h:=inline_append (pre++a++b++m) j (z++post) 0 (by change 0 < 1;decide)
    rw [atJ,Nat.add_zero] at h
    simpa only [j,replayGroupCode,List.append_assoc,List.getElem?_cons_zero] using h
  · have h:=projection_callback_end_append (pre++a++b++m++j) post
    rw [atZ] at h
    simpa only [replayGroupCode,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.FirstLearnedGroupHash -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM SoundProof

set_option maxRecDepth 8192 in
theorem learned_group_append (pre post : Program) :
    LearnedGroupAt (pre++learnedGroupCode pre.length++post) pre.length := by
  let a:=projectionCallbackContinueCode pre.length
  let b:=replayGroupCode (pre.length+414)
  constructor
  · simpa only [learnedGroupCode,a,b,List.append_assoc] using projection_callback_continue_append pre (b++post)
  · have h:=replay_group_append (pre++a) post
    rw [List.length_append,show a.length=414 from rfl] at h
    simpa only [learnedGroupCode,a,b,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedSlot -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem seed_slot_append (pre post : Program) : SeedSlotAt (pre++seedSlotCode++post) pre.length := by
  let a:=seedLoadArgs.map Assignment.instr
  let b:=getFieldCode
  let c:=seedStoreArgs.map Assignment.instr
  have al : a.length=4 := rfl
  have bl : b.length=16 := rfl
  have cl : c.length=8 := rfl
  constructor
  · intro j h
    simpa only [seedSlotCode,a,b,c,List.append_assoc,List.getElem?_map] using inline_append pre a (b++(c++(putFieldCode++post))) j (al ▸ h)
  · intro j h
    have item:=inline_append (pre++a) b (c++(putFieldCode++post)) j (bl ▸ h)
    rw [List.length_append,al] at item
    simpa only [seedSlotCode,a,b,c,List.append_assoc] using item
  · intro j h
    have item:=inline_append (pre++a++b) c (putFieldCode++post) j (cl ▸ h)
    rw [List.length_append,List.length_append,al,bl] at item
    simpa only [seedSlotCode,a,b,c,List.append_assoc,List.getElem?_map] using item
  · intro j h
    have item:=inline_append (pre++a++b++c) putFieldCode post j h
    rw [List.length_append,List.length_append,List.length_append,al,bl,cl] at item
    simpa only [seedSlotCode,a,b,c,List.append_assoc] using item

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedClear -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem seed_clear_append (pre post : Program) : SeedClearAt (pre++seedClearCode++post) pre.length := by
  let a:=seedClearArgs.map Assignment.instr
  have al : a.length=5 := rfl
  constructor
  · intro j h
    simpa only [seedClearCode,a,List.append_assoc,List.getElem?_map] using inline_append pre a (putFieldCode++post) j (al ▸ h)
  · intro j h
    have atJ:=inline_append (pre++a) putFieldCode post j h
    rw [List.length_append,al] at atJ
    simpa only [seedClearCode,a,List.append_assoc] using atJ

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedControl -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

private theorem lemma92ProjectionSeedControl_seed_choose_append (pre post : Program) (body done : ℕ) :
    SeedChooseAt (pre++seedChooseCode body done++post) pre.length body done := by
  let a:=seedChooseOps.map Assignment.instr
  let tail : Program := [.bltz 35 body,.jmp done]
  have al : a.length=4 := rfl
  have endAt (j : ℕ) (h : j<2) : (pre++seedChooseCode body done++post)[pre.length+4+j]?=tail[j]? := by
    have pos:=inline_append (pre++a) tail post j (show j< tail.length from h)
    rw [List.length_append,al] at pos; simpa only [seedChooseCode,a,tail,List.append_assoc] using pos
  constructor
  · intro j h
    simpa only [seedChooseCode,a,tail,List.append_assoc,List.getElem?_map] using inline_append pre a (tail++post) j (al ▸ h)
  · exact endAt 0 (by decide)
  · exact endAt 1 (by decide)

private theorem lemma92ProjectionSeedControl_seed_next_append (pre post : Program) (loop : ℕ) :
    SeedNextAt (pre++seedNextCode loop++post) pre.length loop := by
  let a:=seedNextOps.map Assignment.instr
  have al : a.length=8 := rfl
  constructor
  · intro j h
    simpa only [seedNextCode,a,List.append_assoc,List.getElem?_map] using inline_append pre a ([.jmp loop]++post) j (al ▸ h)
  · have pos:=inline_append (pre++a) [.jmp loop] post 0 (show 0<1 from by decide)
    rw [List.length_append,al,Nat.add_zero,show ([.jmp loop]:Program)[0]?=some (.jmp loop) from rfl] at pos
    simpa only [seedNextCode,a,List.append_assoc] using pos

theorem seed_loop_append (pre post : Program) (done : ℕ) :
    SeedLoopAt (pre++seedInitLoop pre.length done++post) pre.length done := by
  let a:=seedClearCode
  let b:=seedChooseCode (pre.length+37) done
  let c:=seedSlotCode
  let e:=seedNextCode pre.length
  have al : a.length=31 := rfl
  have ab : (pre++a++b).length=pre.length+37 := by rw [List.length_append,List.length_append,al]; rfl
  have abc : (pre++a++b++c).length=pre.length+91 := by rw [List.length_append,ab]; rfl
  constructor
  · simpa only [a,b,c,e,seedInitLoop,List.append_assoc] using seed_clear_append pre (b++(c++(e++post)))
  · have pos:=lemma92ProjectionSeedControl_seed_choose_append (pre++a) (c++(e++post)) (pre.length+37) done
    rw [List.length_append,al] at pos; simpa only [a,b,c,e,seedInitLoop,List.append_assoc] using pos
  · have pos:=seed_slot_append (pre++a++b) (e++post)
    rw [ab] at pos; simpa only [a,b,c,e,seedInitLoop,List.append_assoc] using pos
  · have pos:=lemma92ProjectionSeedControl_seed_next_append (pre++a++b++c) post pre.length
    rw [abc] at pos; simpa only [a,b,c,e,seedInitLoop,List.append_assoc] using pos

theorem projection_seed_init_append (pre post : Program) (done : ℕ) :
    ProjectionSeedInitAt (pre++projectionSeedInitCode pre.length done++post) pre.length done := by
  let a:=seedBeginOps.map Assignment.instr
  have al : a.length=6 := rfl
  constructor
  · intro j h
    simpa only [a,projectionSeedInitCode,List.append_assoc,List.getElem?_map] using inline_append pre a (seedInitLoop (pre.length+6) done++post) j (al ▸ h)
  · have pos:=seed_loop_append (pre++a) post done
    rw [List.length_append,al] at pos; simpa only [a,projectionSeedInitCode,List.append_assoc] using pos

end ExactPatternStream.HashProof
end

/- Stage.ProjectionGroupStart -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem projection_group_start_append (pre post : Program) :
    ProjectionGroupStartAt (pre++projectionGroupStartCode pre.length++post) pre.length := by
  let a:=projectionSeedInitCode pre.length (pre.length+106)
  let b:=emptyParserOps.map Assignment.instr
  have al : a.length=106 := rfl
  have bl : b.length=2 := rfl
  constructor
  · simpa only [projectionGroupStartCode,a,b,List.append_assoc] using
      projection_seed_init_append pre (b++pauseLabelCode++post) (pre.length+106)
  · intro j hj
    have h:=inline_append (pre++a) b (pauseLabelCode++post) j (bl ▸ hj)
    rw [List.length_append,al] at h
    simpa only [projectionGroupStartCode,a,b,List.append_assoc,List.getElem?_map] using h
  · have h:=pause_label_append (pre++a++b) post
    rw [List.length_append,List.length_append,al,bl] at h
    simpa only [projectionGroupStartCode,a,b,List.append_assoc,Nat.add_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionGroupFirst -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof CounterProof PackedRAM

theorem projection_group_first_append (pre post : Program) :
    ProjectionGroupFirstAt (pre++projectionGroupFirstCode pre.length++post) pre.length := by
  let a:Program:=[.bor 56 37 37]
  let b:=projectionGroupStartCode (pre.length+1)
  let c:Program:=[.bor 37 56 56]
  have al : a.length=1 := rfl
  have bl : b.length=149 := rfl
  constructor
  · have h:=inline_append pre a (b++c++post) 0 (by decide)
    simpa only [projectionGroupFirstCode,a,b,c,List.append_assoc,Nat.add_zero,List.getElem?_cons_zero] using h
  · have h:=projection_group_start_append (pre++a) (c++post)
    rw [List.length_append,al] at h
    simpa only [projectionGroupFirstCode,a,b,c,List.append_assoc] using h
  · have h:=inline_append (pre++a++b) c post 0 (by decide)
    rw [List.length_append,List.length_append,al,bl,Nat.add_zero] at h
    simpa only [projectionGroupFirstCode,a,b,c,List.append_assoc,Nat.add_assoc,List.getElem?_cons_zero] using h

end ExactPatternStream.HashProof
end

/- Stage.FirstLearnedGroupFromRecord -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof

set_option maxRecDepth 8192 in
theorem learned_record_group_append (pre post : Program) :
    LearnedRecordGroupAt (pre++learnedRecordGroupCode pre.length++post) pre.length := by
  let a:=projectionGroupFirstCode pre.length
  let b:=learnedGroupCode (pre.length+151)
  constructor
  · simpa only [learnedRecordGroupCode,a,b,List.append_assoc] using projection_group_first_append pre (b++post)
  · have h:=learned_group_append (pre++a) post
    rw [List.length_append,show a.length=151 from rfl] at h
    simpa only [learnedRecordGroupCode,a,b,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.LevelDimensions -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

private theorem lemma92LevelDimensions_positions (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree) (AP : List Bool)
    (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    let B:=buildFrom F fuel i w P AP T AT RP RT sP sT
    ∀ j< B.length, (lvl B j).i=i+j ∧ j≤ fuel ∧ (lvl B j).P.length≤ P.length := by
  dsimp only
  induction fuel generalizing i w P AP T AT RP RT sP sT with
  | zero => intro j hj; have he : j=0 := by simpa [buildFrom] using hj
            subst j; exact ⟨rfl,le_rfl,le_rfl⟩
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hs
    · intro j hj; have he : j=0 := by simpa using hj
      subst j; exact ⟨rfl,Nat.zero_le _,le_rfl⟩
    · intro j hj; have he : j=0 := by simpa using hj
      subst j; exact ⟨rfl,Nat.zero_le _,le_rfl⟩
    · intro j hj; cases j with
      | zero => exact ⟨rfl,Nat.zero_le _,le_rfl⟩
      | succ j =>
        obtain ⟨idn,lim,sz⟩:=ih _ _ _ _ _ _ _ _ _ _ j (Nat.lt_of_succ_lt_succ hj)
        have step:=parent_length F i w _ (runLength (labels P) ((labels P).getD 1 default)) _ P AP (trigger_parameters (labels P) hl hs).2.2
        exact ⟨idn.trans (by omega),by omega,sz.trans (by nlinarith)⟩

theorem dimensions (F : GroupHash) (P T : List ℕ) (i : ℕ) (hi : i≤ topIndex (build F P T)) :
    let B:=build F P T
    (lvl B i).i=i ∧ topIndex B≤ P.length+2 ∧ (lvl B i).P.length≤ P.length+1 := by
  let B:=build F P T
  have hn : B≠[] := by apply buildFrom_ne_nil
  have hh : topIndex B< B.length := by have:=List.length_pos_iff.mpr hn; unfold topIndex; omega
  have all:=lemma92LevelDimensions_positions F (P.length+2) 0 1 (.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true))
    (false :: List.replicate (P.length+1) true) (T.map (fun a => ParseTree.base (.sym a) true))
    (List.replicate (T.length+1) true) [] [] [] []
  have now:=all i (hi.trans_lt hh)
  exact ⟨by simpa [build] using now.1,(all _ hh).2.1,by simpa [build] using now.2.2⟩

end ExactPatternStream.SoundProof
end

/- Stage.ProjectionScannedCallback -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof ImplementationProof

theorem scanned_callback_append (pre post : Program) :
    ScannedCallbackAt (pre++scannedCallbackCode pre.length++post) pre.length := by
  let a:=scannedGroupCode
  let b:=(hashRoundCountCode.take 21).map (offsetInstr (pre.length+34))
  let c:=scannedBankOps.map Assignment.instr
  let g:Program:=[.bor 37 56 56]
  have al:a.length=34 := rfl
  have bl:b.length=21 := rfl
  have cl:c.length=10 := rfl
  have atA:(pre++a).length=pre.length+34 := by rw [List.length_append,al]
  have atB:(pre++a++b).length=pre.length+55 := by rw [List.length_append,atA,bl]
  have atC:(pre++a++b++c).length=pre.length+65 := by rw [List.length_append,atB,cl]
  constructor
  · intro j hj
    simpa only [scannedCallbackCode,a,b,c,g,List.append_assoc] using inline_append pre a (b++c++g++post) j (al ▸ hj)
  · have h:=atBoundary_append (pre++a) hashRoundCountCode (c++g++post) 21 (by decide)
    rw [atA] at h
    simpa only [a,b,c,g,scannedCallbackCode,List.append_assoc] using h
  · intro j hj
    have h:=inline_append (pre++a++b) c (g++post) j (cl ▸ hj)
    rw [atB] at h
    simpa only [a,b,c,g,scannedCallbackCode,List.append_assoc,List.getElem?_map] using h
  · have h:=inline_append (pre++a++b++c) g post 0 (by decide)
    rw [atC,Nat.add_zero] at h
    simpa only [a,b,c,g,scannedCallbackCode,List.append_assoc,List.getElem?_cons_zero] using h

end ExactPatternStream.HashProof
end

/- Stage.FirstLearnedScanned -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof ImplementationProof

theorem scanned_learned_append (pre post : Program) :
    ScannedLearnedAt (pre++scannedLearnedCode pre.length++post) pre.length := by
  let a:=scannedCallbackCode pre.length
  let b:=scannedReplayArgs.map Assignment.instr
  let c:=learnedRecordGroupCode (pre.length+69)
  have al : a.length=66 := rfl
  have bl : b.length=3 := rfl
  constructor
  · simpa only [a,b,c,scannedLearnedCode,List.append_assoc] using scanned_callback_append pre (b++c++post)
  · intro j hj
    have eq:=inline_append (pre++a) b (c++post) j (bl ▸ hj)
    rw [List.length_append,al] at eq
    simpa only [a,b,c,scannedLearnedCode,List.getElem?_map,List.append_assoc] using eq
  · have eq:=learned_record_group_append (pre++a++b) post
    rw [List.length_append,List.length_append,al,bl,Nat.add_assoc] at eq
    simpa only [a,b,c,scannedLearnedCode,List.append_assoc] using eq

end ExactPatternStream.HashProof
end

/- Stage.FirstCounterMergeValue -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem parent_value_layout {Q : Program} {e x y dst : ℕ}
    (site : ∀ i<17,Q[e+i]?=(parentValueCode e x y dst)[i]?) : ParentValueAt Q e x y dst := by
  constructor
  · intro i hi;rw [site _ (by omega)];interval_cases i <;> rfl
  · intro i hi
    rw [Nat.add_assoc,site (4+i) (by omega)]
    interval_cases i <;> rfl
  · rw [site 16 (by decide)];rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstCounterLoopControl -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof

set_option maxRecDepth 5000 in
theorem parent_loop_layout {Q : Program} {e : ℕ}
    (site : ∀ i<78,Q[e+i]?=(parentLoopCode e)[i]?) : ParentLoopAt Q e := by
  constructor
  · intro i hi;rw [site i (by omega)];interval_cases i <;> rfl
  · rw [site 2 (by decide)];rfl
  · intro i hi;rw [Nat.add_assoc,site (3+i) (by omega)];interval_cases i <;> rfl
  · apply parent_value_layout
    intro i hi;rw [Nat.add_assoc,site (9+i) (by omega)];interval_cases i <;> rfl
  · apply parent_value_layout
    intro i hi;rw [Nat.add_assoc,site (26+i) (by omega)];interval_cases i <;> rfl
  · apply parent_value_layout
    intro i hi;rw [Nat.add_assoc,site (43+i) (by omega)];interval_cases i <;> rfl
  · rw [site 60 (by decide)];rfl
  · apply parent_value_layout
    intro i hi;rw [Nat.add_assoc,site (61+i) (by omega)];interval_cases i <;> rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.FusedLevel -/
section
namespace ExactPatternStream.ImplementationProof
variable {I D B : Type}

private theorem lemma92FusedLevel_markers_last (c : ℕ) (item : I) (init : D) (step : D→Label→D)
    (finish : D→B) (marker : Label) (n : ℕ) (d : D) (bit : Bool) :
    groupFeed c (init,false) (groupBitStep step) (fun p=>(finish p.1,p.2))
      n (d,bit) (markerEvents item marker (n+1)) =
      (List.replicate (n+1) (.leaf item)++[.done (finish (addMarkers step marker (n+1) d),true)],
        c+1,(init,false)) := by
  induction n generalizing d bit with
  | zero => rfl
  | succ n ih =>
    have sub:=ih (step d marker) false
    change (LevelEvent.leaf item::(groupFeed c (init,false) (groupBitStep step) _
        n (step d marker,false) (markerEvents item marker (n+1))).1,
      (groupFeed c (init,false) (groupBitStep step) _
        n (step d marker,false) (markerEvents item marker (n+1))).2)=_
    rw [sub]
    rfl

theorem fused_packet_correct (c : ℕ) (item : I) (init : D) (step : D→Label→D)
    (finish : D→B) (marker a : Label) (hit : Bool) (r : ℕ) (d : D) (bit : Bool) :
    let p:=fusedPacket c init step finish marker a hit r d
    groupFeed c (init,false) (groupBitStep step) (fun q=>(finish q.1,q.2)) r (d,bit)
      (padPacket item marker a hit r)=(p.events item,p.remaining,p.state) := by
  cases hit with
  | false => cases r <;> rfl
  | true =>
    cases r with
    | zero => rfl
    | succ n => exact lemma92FusedLevel_markers_last c item init step finish marker n (step d a) false

theorem pad_reset (c : ℕ) : (padResidue c (-1)).val=c+1 := by
  change ((-1:ℤ)%((c:ℤ)+2)).toNat=c+1
  rw [show (-1:ℤ)=(c:ℤ)+1-((c:ℤ)+2) by ring,Int.sub_emod_right,
    Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem fused_countdown (c : ℕ) (init : D) (step : D→Label→D) (finish : D→B)
    (marker a : Label) (hit : Bool) (r : Fin (c+2)) (d : D) :
    (fusedPacket c init step finish marker a hit r.val d).remaining=(padEmit c marker a hit r).2.val := by
  cases hit with
  | true => exact (pad_reset c).symm
  | false =>
    obtain ⟨n,hn⟩:=r
    cases n with
    | zero => exact (pad_reset c).symm
    | succ n =>
      change n=((((n+1:ℕ):ℤ)-1)%((c:ℤ)+2)).toNat
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega

theorem fused_read_correct (u v marker : Label) (c : ℕ) (item : I) (init : D) (step : D→Label→D)
    (finish : D→B) (q : TriggerState c) (r : Fin (c+2)) (d : D×Bool) (es : List (LevelEvent I Label)) :
    fusedRead u v marker c item init step finish q r.val d es=
      (groupFeed c (init,false) (groupBitStep step) (fun z=>(finish z.1,z.2))
        r.val d (padForward u v marker c item q r es)).1 := by
  induction es generalizing q r d with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | leaf x =>
      exact congrArg (List.cons (LevelEvent.leaf (α:=B×Bool) x)) (ih q r d)
    | done a =>
      have cp:=fused_packet_correct c item init step finish marker a (triggerHit u v c q a) r.val d.1 d.2
      have count:=fused_countdown c init step finish marker a (triggerHit u v c q a) r d.1
      simp only [fusedRead,padForward,groupFeed_append,cp]
      rw [count,ih]

theorem fused_level (u v marker : Label) (c : ℕ) (item : I) (first : Bool)
    (init : D) (step : D→Label→D) (finish : D→B) (es : List (LevelEvent I Label)) :
    fusedRead u v marker c item init step finish (triggerStart c first) (c+1) (init,false) es =
      (runLevel u v marker c item first init step finish es).1 := by
  simpa [runLevel,pad_reset] using
    fused_read_correct u v marker c item init step finish (triggerStart c first) (padResidue c (-1)) (init,false) es

end ExactPatternStream.ImplementationProof
end

/- Stage.FlatScheduler -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch

private theorem lemma92FlatScheduler_bypass {I S R : Type} (sink : R→LevelEvent I Label→R) (fs : List (FlatStage I S))
    (item : I) (n : ℕ) (tail : List (LevelEvent I Label)) (acc : R) :
    sweepHandler.feed sink fs acc (List.replicate n (.leaf item)++tail)=
      sweepHandler.feed sink fs (repeatLeaves sink item n acc) tail := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    change sweepHandler.feed sink fs (sink acc (.leaf item)) (List.replicate n (.leaf item)++tail)=_
    exact ih _

private theorem lemma92FlatScheduler_sweep_one {I S R : Type} (sink : R→LevelEvent I Label→R) (f : FlatStage I S)
    (fs : List (FlatStage I S)) (acc : R) (e : LevelEvent I Label) :
    let z:=singleFlat f e
    let q:=sweepHandler.feed sink fs acc z.2
    sweepHandler.push sink (f::fs) acc e=(z.1::q.1,q.2) := by
  cases e with
  | leaf _ => rfl
  | done a =>
    let z:=f.update f.state a
    let up:={f with state:=z.1}
    let base:=repeatLeaves sink f.item z.2.1 acc
    let tail:=z.2.2.toList.map (fun v => LevelEvent.done (L:=I) v)
    change (up::(sweep sink fs z.2.2 base).1,(sweep sink fs z.2.2 base).2)=
      (up::(sweepHandler.feed sink fs acc (List.replicate z.2.1 (.leaf f.item)++tail)).1,
        (sweepHandler.feed sink fs acc (List.replicate z.2.1 (.leaf f.item)++tail)).2)
    rw [lemma92FlatScheduler_bypass]
    dsimp only [base,tail]
    cases h : z.2.2 with
    | none => cases fs <;> rfl
    | some v => rfl

private theorem lemma92FlatScheduler_sweep_batch {I S R : Type} (sink : R→LevelEvent I Label→R)
    (f : FlatStage I S) (fs : List (FlatStage I S)) (acc : R) (es : List (LevelEvent I Label)) :
    let z:=events singleFlat f es
    let q:=sweepHandler.feed sink fs acc z.2
    sweepHandler.feed sink (f::fs) acc es=(z.1::q.1,q.2) := by
  induction es generalizing f fs acc with
  | nil => rfl
  | cons x xs ih =>
    have step:=lemma92FlatScheduler_sweep_one sink f fs acc x
    dsimp only at step
    simp only [Handler.feed,List.foldl_cons,step,events,List.foldl_append]
    apply ih

theorem sweep_correct {I S R : Type} (sink : R→LevelEvent I Label→R)
    (stages : List (FlatStage I S)) (acc : R) (es : List (LevelEvent I Label)) :
    (sweepHandler.feed sink stages acc es).2=(flatSequence stages es).foldl sink acc := by
  induction stages generalizing acc es with
  | nil =>
    induction es generalizing acc with
    | nil => rfl
    | cons e es ih => cases e <;> exact ih _
  | cons f fs ih =>
    rw [lemma92FlatScheduler_sweep_batch]; exact ih _ _

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingPacket -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch OnlineReport

theorem packet_sweep {I S R : Type} (sink : R→LevelEvent I Label→R)
    (fs : List (FlatStage I S)) (carry : Option Label) (r : R) :
    let q:=packetSweep fs carry
    sweep sink fs carry r=(q.1,q.2.trace.foldl sink r) := by
  have repeated (i : I) (n : ℕ) (x : R) :
      repeatLeaves sink i n x=(List.replicate n (LevelEvent.leaf i)).foldl sink x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => simpa only [repeatLeaves,List.replicate_succ,List.foldl_cons] using ih (sink x (.leaf i))
  induction fs generalizing carry r with
  | nil => cases carry <;> rfl
  | cons f fs ih =>
    cases carry with
    | none => rfl
    | some a =>
      let z:=f.update f.state a
      let up:=packetSweep fs z.2.2
      change ({f with state:=z.1}::(sweep sink fs z.2.2 _).1,(sweep sink fs z.2.2 _).2)=_
      rw [ih,repeated]
      simp [packetSweep,TopPacket.trace,z,List.foldl_append]

theorem discover_packet {p : ℕ} (a : ZMod p) (q : Probe) (d : ℕ×ZMod p)
    (packet : TopPacket LeafItem) (future : List (LevelEvent LeafItem Label)) :
    let z:=probePacket a q d packet
    discoverDigest a q d (packet.trace++future)=
      if z.2.2 then ((z.1,z.2.1),some future) else discoverDigest a z.1 z.2.1 future := by
  have leaves (ls : List LeafItem) (tail : List (LevelEvent LeafItem Label)) (init : ℕ×ZMod p) :
      discoverDigest a q init (ls.map LevelEvent.leaf++tail)=
        discoverDigest a q (ls.foldl (fun t i=> patternStep a t (some i)) init) tail := by
    induction ls generalizing init with
    | nil => rfl
    | cons x xs ih => exact ih _
  obtain ⟨ls,x⟩:=packet
  cases x with
  | none => simpa [TopPacket.trace,probePacket] using leaves ls future d
  | some x =>
    rw [TopPacket.trace,List.append_assoc,leaves]
    simp [probePacket,discoverDigest]
    split <;> simp_all

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingSweep -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport Dispatch

private theorem lemma92TrainingSweep_probe_trace {p : ℕ} (a : ZMod p) (q : Probe) (d : ℕ×ZMod p)
    (v : TopPacket LeafItem) :
    v.trace.foldl (trainSink a) (q,d,false)=probePacket a q d v := by
  have items (ls : List LeafItem) (t : ℕ×ZMod p) :
      (ls.map (LevelEvent.leaf (α:=Label))).foldl (trainSink a) (q,t,false) =
        (q,ls.foldl (fun b x=> patternStep a b (some x)) t,false) := by
    induction ls generalizing t with
    | nil => rfl
    | cons x xs ih => exact ih _
  obtain ⟨ls,parent⟩:=v
  cases parent <;> simp [TopPacket.trace,List.foldl_append,items,probePacket,trainSink]

theorem train_sweep_discover {p : ℕ} {S : Type} (a : ZMod p) (fs : List (FlatStage LeafItem S))
    (q : Probe) (d : ℕ×ZMod p) (x : ℕ) (future : List (LevelEvent LeafItem Label)) :
    let v:=packetSweep fs (some (.raw x))
    let next:=trainSweep a fs q d x
    next.1=v.1 ∧ discoverDigest a q d (.leaf (.one (.sym x))::(v.2.trace++future))=
      if next.2.2.2 then ((next.2.1,next.2.2.1),some future)
      else discoverDigest a next.2.1 next.2.2.1 future := by
  unfold trainSweep
  rw [packet_sweep,lemma92TrainingSweep_probe_trace]
  exact ⟨rfl,discover_packet a q _ _ _⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingProbeState -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport ImplementationProof

theorem training_probe_frame {w : ℕ} (enc : Label → BitVec w) {c d : Config w}
    (q : Probe) (mem : ∀ j, j∈({0,1,2,3,6} : Finset ℕ) → d.mem j=c.mem j)
    (rep : trainingProbeRep enc c q) : trainingProbeRep enc d q := by
  have h0 := mem 0 (by decide)
  have h1 := mem 1 (by decide)
  have h2 := mem 2 (by decide)
  have h3 := mem 3 (by decide)
  have h6 := mem 6 (by decide)
  cases q <;> simpa only [trainingProbeRep,h0,h1,h2,h3,h6] using rep

end ExactPatternStream.MachineProof
end

/- Stage.CallerRegisterBank -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

@[simp] theorem copyBank_length (src dst n : ℕ) : (copyBank src dst n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [copyBank,ih]

end ExactPatternStream.MachineProof
end

/- Stage.FirstCountHeaderInstall -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof

theorem first_count_length (entry : ℕ) : (firstCountCode entry).length=145 := by
  simp only [firstCountCode,List.length_append,List.length_map,copyBank_length]
  rfl

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.PatternPhaseRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem pattern_phase_dispatch {w base again finish : ℕ} {Q : Program}
    (code : ∀ i < 4, Q[base+i]? = (patternPhaseCode again finish)[i]?)
    (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc = base)
    (unit : (c.mem 8).toNat = 1) (remaining : ℕ) (count : (c.mem 172).toNat = remaining)
    (positive : 0 < remaining) (cap : 2*remaining < 2^w) :
    let t := if remaining = 1 then 3 else 4
    let d := run Q ω c t
    d.pc = (if remaining = 1 then finish else again) ∧
    (d.mem 172).toNat = remaining-1 ∧ d.input = c.input ∧
    d.output = c.output ∧ d.coinPos = c.coinPos ∧
    (∀ r, r ≠ 172 → r ≠ 173 → d.mem r = c.mem r) ∧
    d.written = insert 173 (insert 172 c.written) := by
  have fetch0 : Q[base]? = some (.sub 172 172 8) := by simpa [patternPhaseCode] using code 0 (by decide)
  have fetch1 : Q[base+1]? = some (.sub 173 172 8) := code 1 (by decide)
  have fetch2 : Q[base+2]? = some (.bltz 173 finish) := code 2 (by decide)
  have fetch3 : Q[base+3]? = some (.jmp again) := code 3 (by decide)
  let x := c.mem 172-c.mem 8
  have xval : x.toNat = remaining-1 := by
    change (c.mem 172-c.mem 8).toNat = _
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,count,unit]; omega),count,unit]
  have sign : (x-c.mem 8).msb = decide (remaining=1) := by
    rw [signed_compare _ _ (by omega) (by omega),xval,unit]
    have eq : remaining-1 < 1 ↔ remaining = 1 := by omega
    simp only [eq]
  let a := c.assign 172 x
  let b := a.assign 173 (x-c.mem 8)
  have first : step Q ω c = a := by simp [step,pc,fetch0,a,x]
  have apc : a.pc = base+1 := by simp [a,Config.assign,pc]
  have second : step Q ω a = b := by
    rw [step,apc,fetch1]
    simp [a,b,Config.assign]
  have bpc : b.pc = base+2 := by simp [a,b,Config.assign,pc,Nat.add_assoc]
  have test : (b.mem 173).msb = decide (remaining=1) := by
    simpa [a,b,Config.assign] using sign
  have pair : run Q ω c 2 = b := by
    change run Q ω c (1+1) = _
    rw [run_succ,run_succ,run_zero,first,second]
  have writes (r : ℕ) (h₁ : r ≠ 172) (h₂ : r ≠ 173) : b.mem r=c.mem r := by
    simp [a,b,Config.assign,Function.update_of_ne h₁,Function.update_of_ne h₂]
  have val : (b.mem 172).toNat = remaining-1 := by simpa [a,b,Config.assign] using xval
  dsimp only
  by_cases last : remaining=1
  · rw [if_pos last,if_pos last,show (3:ℕ)=2+1 from rfl,run_succ,pair]
    simp [step,bpc,fetch2,test,last]
    exact ⟨by simpa [last] using val,rfl,rfl,rfl,writes,rfl⟩
  · let e := {b with pc := base+3}
    have third : step Q ω b = e := by
      simp [step,bpc,fetch2,test,last,e,Nat.add_assoc]
    have fourth : step Q ω e = {b with pc := again} := by
      simp [step,e,fetch3]
    rw [if_neg last,if_neg last,show (4:ℕ)=(2+1)+1 from rfl,run_succ,run_succ,pair,third,fourth]
    exact ⟨rfl,val,rfl,rfl,rfl,writes,rfl⟩

end ExactPatternStream.MachineProof
end

/- Stage.SeedFirstCursor -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof SeedRow

theorem first_cursor_prefix_length (bank cache paused : ℕ) :
    (firstCursorPrefix bank cache paused).length=235 := by
  have init : firstPatternBootCode.length=52 := rfl
  have call : (hashPrimeCallCode 54 172 171 bank cache).length=55 := rfl
  have calcLen : (parameterCode (109+18) cache).length=80 := rfl
  have storeLen : (storeParameterOps cache).length=2 := rfl
  simp only [firstCursorPrefix,List.length_append,init,List.length_cons,List.length_nil,call,parameterCacheCode,
    List.length_map,copyBank_length,calcLen,storeLen,emptyCursorOps]

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.OutputClock -/
section
namespace ExactPatternStream.OutputClock
open DynBrooks MachineProof

theorem width_cap (n : ℕ) : 4*n < 2^(4*ell n) := by
  have h := MainProof.lt_pow_ell n
  have hp := MainProof.ell_pos n
  have e : 4 ≤ 2^(3*ell n) := by
    exact Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 2 ≤ 3*ell n)
  calc
    _ < 4*2^(ell n) := Nat.mul_lt_mul_of_pos_left h (by decide)
    _ ≤ 2^(3*ell n)*2^(ell n) := Nat.mul_le_mul_right _ e
    _ = _ := by rw [←pow_add]; congr 1; omega

end ExactPatternStream.OutputClock
end

/- Stage.FirstAdaptivePromotion -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof OnlineReport SeedRow PackedRAM MeasureTheory

private theorem lemma92FirstAdaptivePromotion_first_adaptive_lock_length (finish : ℕ) : (firstAdaptiveLockPrefix finish).length=288 := by
  simp only [firstAdaptiveLockPrefix,seededCountPrefix,List.length_append,first_cursor_prefix_length,
    show firstPatternPacketCode.length=20 from rfl,show (patternPhaseCode 259 finish).length=4 from rfl,
    show (countingRoundCode 259 288 finish).length=29 from rfl]

private theorem lemma92FirstAdaptivePromotion_first_adaptive_row_length (finish : ℕ) : (firstAdaptiveRowPrefix finish).length=389 := by
  rw [firstAdaptiveRowPrefix,List.length_append,lemma92FirstAdaptivePromotion_first_adaptive_lock_length]
  rfl

theorem first_adaptive_continuation_length (finish : ℕ) :
    (firstAdaptiveProgram finish []).length = 511 := by
  have row (entry : ℕ) : (countedRowCode entry 174 192 195).length=122 := by
    simp only [countedRowCode,List.length_append,List.length_map,copyBank_length,List.length_take]
    rfl
  rw [firstAdaptiveProgram,List.length_append,List.length_append,lemma92FirstAdaptivePromotion_first_adaptive_row_length,row]
  rfl

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstRecordCode -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

theorem first_record_code_length : (firstRecordCode 511).length=387 := by
  have rootLen : (firstRootSetupCode 511).length=236 := by
    simp only [firstRootSetupCode,List.length_append,first_count_length]
    rfl
  have writerLen : (initializeTrainedCode (511+254)).length=133 := by
    simp only [initializeTrainedCode,List.length_append,List.length_map,List.length_take,
      show trainLockedCode.length=58 from rfl]
    rfl
  simp only [firstRecordCode,List.length_append,rootLen,firstRecordSave,List.length_map,
    copyBank_length,writerLen]

theorem first_public_record_snoc (finish : ℕ) (post : Program) :
    firstPublicRecordProgram finish post=firstPublicRecordProgram finish []++post := by
  simp only [firstPublicRecordProgram,firstAdaptiveProgram,List.append_nil,List.append_assoc]

theorem first_public_record_length (finish : ℕ) : (firstPublicRecordProgram finish []).length=898 := by
  have eqn : firstPublicRecordProgram finish []=firstAdaptiveProgram finish []++firstRecordCode 511 := by
    simp only [firstPublicRecordProgram,firstAdaptiveProgram,List.append_nil,List.append_assoc]
  rw [eqn,List.length_append,first_adaptive_continuation_length,first_record_code_length]

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstPatternChange -/
section
universe u

namespace ExactPatternStream.ImplementationProof

theorem canonical_first_change {α : Type u} [DecidableEq α]
    (P : List α) (hm : 1 ≤ P.length)
    (nonconstant : P ≠ List.replicate P.length (P[0]'hm)) :
    let head := P[0]'hm
    let j := P.findIdx (fun a => decide (a ≠ head))
    ∃ (live : j < P.length), 0 < j ∧ P[j] ≠ head ∧
      (∀ i, (hi : i < j) → P[i]'(Nat.lt_trans hi live) = head) ∧
      ∀ r, (hr : r < P.length) → P[r] ≠ head →
        (∀ i, (hi : i < r) → P[i]'(Nat.lt_trans hi hr) = head) → r = j := by
  intro head j
  let pred := fun a => decide (a ≠ head)
  have live : j < P.length := by
    apply Classical.byContradiction
    intro h
    have cap : j ≤ P.length := List.findIdx_le_length
    have eq : P.findIdx pred = P.length := by change j = _; omega
    apply nonconstant
    apply List.eq_replicate_of_mem
    intro x hx
    have hx' := List.findIdx_eq_length.mp eq x hx
    simpa [pred, head] using hx'
  have spec := (List.findIdx_eq (p := pred) (xs := P) live).mp (show P.findIdx pred = j from rfl)
  have different : P[j] ≠ head := by simpa [pred] using spec.1
  have same (i : Nat) (hi : i < j) : P[i]'(Nat.lt_trans hi live) = head := by
    simpa [pred] using spec.2 i hi
  have positive : 0 < j := by
    apply Classical.byContradiction
    intro h
    have zero : j=0 := by omega
    exact different (by simp [zero,head])
  refine ⟨live,positive,different,same,?_⟩
  intro r hr diff earlier
  exact ((List.findIdx_eq (p := pred) (xs := P) hr).mpr
    ⟨by simpa [pred] using diff,fun i hi => by simpa [pred] using earlier i hi⟩).symm

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstDigestProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

set_option maxRecDepth 8192 in
theorem first_digest_layout (pre post : Program) :
    FirstDigestAt (pre++firstDigestCode pre.length++post) pre.length := by
  let e:=pre.length
  let load:=firstHashLoad.map Assignment.instr
  let test:=hashReturnSelectCode (e+15) (e+26) (e+48)
  let args:=firstDigestShortArgs.map Assignment.instr
  let short:=firstShortGroupOps.map Assignment.instr
  let jump : Program:=[.jmp (e+2186)]
  let long:=scannedLearnedCode (e+48)
  have p1 : (pre++load).length=e+15 := by rw [List.length_append];rfl
  have p2 : (pre++load++test).length=e+26 := by rw [List.length_append,p1];rfl
  have p3 : (pre++load++test++args).length=e+31 := by rw [List.length_append,p2];rfl
  have p4 : (pre++load++test++args++short).length=e+47 := by rw [List.length_append,p3];rfl
  have p5 : (pre++load++test++args++short++jump).length=e+48 := by rw [List.length_append,p4];rfl
  constructor
  · intro i hi
    simpa only [firstDigestCode,e,load,test,args,short,jump,long,List.append_assoc,List.getElem?_map] using
      inline_append pre load (test++args++short++jump++long++post) i hi
  · intro i hi
    have v:=inline_append (pre++load) test (args++short++jump++long++post) i hi
    rw [p1] at v
    simpa only [firstDigestCode,e,load,test,args,short,jump,long,List.append_assoc] using v
  · intro i hi
    have v:=inline_append (pre++load++test) args (short++jump++long++post) i hi
    rw [p2] at v
    simpa only [firstDigestCode,e,load,test,args,short,jump,long,List.append_assoc,List.getElem?_map] using v
  · intro i hi
    have v:=inline_append (pre++load++test++args) short (jump++long++post) i hi
    rw [p3] at v
    simpa only [firstDigestCode,e,load,test,args,short,jump,long,List.append_assoc,List.getElem?_map] using v
  · have v:=inline_append (pre++load++test++args++short) jump (long++post) 0 (by simp [jump])
    rw [p4,Nat.add_zero] at v
    simpa only [firstDigestCode,e,load,test,args,short,jump,long,List.append_assoc,List.getElem?_cons_zero] using v
  · have v:=scanned_learned_append (pre++load++test++args++short++jump) post
    rw [p5] at v
    simpa only [firstDigestCode,e,load,test,args,short,jump,long,List.append_assoc] using v

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstPublicDigest -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1800000 in
theorem first_public_digest_layout (finish : ℕ) (post : Program) :
    let Q:=firstPublicDigestProgram finish post
    FirstDigestAt Q 994 ∧ ∀ i,Q[3180+i]?=post[i]? := by
  intro Q
  let p:=firstPublicRecordProgram finish []
  let pre:=p++firstReadbackCode 898
  have lenP : p.length=898 := first_public_record_length finish
  have lenR : (firstReadbackCode 898).length=96 := by
    simp only [firstReadbackCode,List.length_append,List.length_map,List.length_take];rfl
  have len : pre.length=994 := by rw [show pre=p++firstReadbackCode 898 from rfl,List.length_append,lenP,lenR]
  have expand : Q=pre++firstDigestCode 994++post := by
    change firstPublicRecordProgram finish _=_
    rw [first_public_record_snoc]
    simp only [pre,p,List.append_assoc]
  have s:=first_digest_layout pre post
  rw [len] at s
  refine ⟨expand ▸ s,?_⟩
  intro i
  have longSize : (scannedLearnedCode 1042).length=2138 := by decide
  have size : (firstDigestCode 994).length=2186 := by
    simp only [firstDigestCode,List.length_append,List.length_map,show 994+48=1042 from rfl,longSize]
    rfl
  have codeSize : (pre++firstDigestCode 994).length=3180 := by rw [List.length_append,len,size]
  rw [expand,List.getElem?_append_right (by rw [codeSize];omega),codeSize,Nat.add_sub_cancel_left]

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainedScannedParent -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

theorem scanned_parent_append (pre post : Program) :
    ScannedParentAt (pre++scannedParentCode pre.length++post) pre.length := by
  let A:=keepScanProbe.map Assignment.instr
  let S:=scannedLearnedCode (pre.length+4)
  let R:=restoreScanProbe.map Assignment.instr
  let F:=trainedFullParentCode (pre.length+2147)
  have al : A.length=4:=rfl
  have sl : S.length=2138:=rfl
  have rl : R.length=5:=rfl
  have fl : F.length=134:=rfl
  constructor
  · intro j hj
    have eq:=inline_append pre A (S++R++F++post) j (al.symm ▸ hj)
    simpa only [scannedParentCode,A,S,R,F,List.append_assoc,List.getElem?_map] using eq
  · have eq:=scanned_learned_append (pre++A) (R++F++post)
    rw [List.length_append,al] at eq
    simpa only [scannedParentCode,A,S,R,F,List.append_assoc] using eq
  · intro j hj
    have eq:=inline_append (pre++A++S) R (F++post) j (rl.symm ▸ hj)
    rw [List.length_append,List.length_append,al,sl] at eq
    simpa only [scannedParentCode,A,S,R,F,List.append_assoc,List.getElem?_map] using eq
  · intro j hj
    have eq:=inline_append (pre++A++S++R) F post j (fl.symm ▸ hj)
    rw [List.length_append,List.length_append,List.length_append,al,sl,rl] at eq
    simpa only [scannedParentCode,A,S,R,F,List.append_assoc] using eq

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainRecordAllocation -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof

private theorem lemma92TrainRecordAllocation_alloc_prefix_length (pre : Program) : (lemma92TrainRecordAllocation_allocPrefix pre).length=pre.length+55 := by
  simp only [lemma92TrainRecordAllocation_allocPrefix,lemma92TrainRecordAllocation_allocSave,lemma92TrainRecordAllocation_allocArgs,List.length_append,List.length_map,copyBank_length]
  rfl

private theorem lemma92TrainRecordAllocation_header_end_len (pre : Program) : (appendHeaderFromCount pre []).length=pre.length+63 := by
  simp only [appendHeaderFromCount, List.length_append,List.length_nil,List.length_map]
  rfl

private theorem lemma92TrainRecordAllocation_header_concat (pre post : Program) :
    appendHeaderFromCount pre post=appendHeaderFromCount pre []++post := by
  simp only [appendHeaderFromCount,List.append_nil]

theorem alloc_append (pre post : Program) :
    allocateTrainedProgram pre post=allocateTrainedProgram pre []++post := by
  simp only [allocateTrainedProgram,lemma92TrainRecordAllocation_header_concat (lemma92TrainRecordAllocation_allocPrefix pre) (lemma92TrainRecordAllocation_allocRestore++post),
    lemma92TrainRecordAllocation_header_concat (lemma92TrainRecordAllocation_allocPrefix pre) lemma92TrainRecordAllocation_allocRestore,List.append_nil,List.append_assoc]

theorem alloc_end_pc (pre : Program) : (allocateTrainedProgram pre []).length=pre.length+166 := by
  rw [allocateTrainedProgram,lemma92TrainRecordAllocation_header_concat,List.length_append,lemma92TrainRecordAllocation_header_end_len,lemma92TrainRecordAllocation_alloc_prefix_length]
  simp only [List.append_nil,lemma92TrainRecordAllocation_allocRestore,List.length_map,copyBank_length]

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.PromotionInstallFrame -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow

theorem promotion_capture_length (pre : Program) : (promotionCapturePrefix pre).length=pre.length+10 := by
  rw [promotionCapturePrefix,List.length_append];rfl

theorem promotion_installed_length (pre : Program) : (promotionInstalledPrefix pre).length=pre.length+309 := by
  rw [promotionInstalledPrefix,List.length_append,alloc_end_pc,promotion_capture_length]
  rfl

theorem promotion_scanner_length (pre : Program) : (promotionScannerPrefix pre).length=pre.length+330 := by
  rw [promotionScannerPrefix,List.length_append,promotion_installed_length];rfl

private theorem lemma92PromotionInstallFrame_allocation_starts (pre post : Program) : ∃ tail,allocateTrainedProgram pre post=pre++tail := by
  let front:=pre++(copyBank 0 80 48).map Assignment.instr++allocateHeaderArgs.map Assignment.instr
  change ∃ tail,appendHeaderFromCount front ((copyBank 80 0 48).map Assignment.instr++post)=pre++tail
  simp only [appendHeaderFromCount,front,List.append_assoc]
  exact ⟨_,rfl⟩

theorem promote_packed_layout (pre post : Program) :
    let Q:=promotePackedProgram pre post
    let capPre:=promotionCapturePrefix pre
    let init:=allocateTrainedProgram capPre []
    let front:=promotionScannerPrefix pre
    let rest:=enterPromotionScanOps.map Assignment.instr++scannedParentCode front.length++post
    (∀ a<10,Q[pre.length+a]?=capturePromotionOps[a]?.map Assignment.instr) ∧
    Q=allocateTrainedProgram capPre (initializeTrainedCode init.length++rest) ∧
    (∀ a<21,Q[(promotionInstalledPrefix pre).length+a]?=enterPromotionScanOps[a]?.map Assignment.instr) ∧
    ScannedParentAt Q front.length := by
  intro Q capPre init front rest
  have eq : Q=allocateTrainedProgram capPre (initializeTrainedCode init.length++rest):=by
    rw [alloc_append]
    simp only [Q,promotePackedProgram,promotionScannerPrefix,promotionInstalledPrefix,rest,front,capPre,init,
      List.append_assoc]
  refine ⟨?_,eq,?_,scanned_parent_append front post⟩
  · intro a ha
    have begins : ∃ tail,Q=pre++capturePromotionOps.map Assignment.instr++tail:=by
      obtain ⟨tail,h⟩ :=lemma92PromotionInstallFrame_allocation_starts capPre (initializeTrainedCode init.length++rest)
      exact ⟨tail,eq.trans h⟩
    obtain ⟨tail,h⟩:=begins
    rw [h]
    simpa only [List.getElem?_map] using inline_append pre (capturePromotionOps.map Assignment.instr) tail a (by exact ha)
  · intro a ha
    have site:=inline_append (promotionInstalledPrefix pre) (enterPromotionScanOps.map Assignment.instr)
      (scannedParentCode front.length++post) a (by exact ha)
    simpa only [Q,front,promotePackedProgram,promotionScannerPrefix,List.append_assoc,List.getElem?_map] using site

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionSampleSite -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

theorem promotion_sample_lengths (pre : Program) :
    (promotionSampleEntry pre).length=pre.length+4 ∧ (promotionSampleReturn pre).length=pre.length+126 ∧
      (promotionSampleExit pre).length=pre.length+150 := by
  have four : (promotionSampleEntry pre).length=pre.length+4:=by rw [promotionSampleEntry,List.length_append];rfl
  have sampler (e : ℕ) : (countedRowCode e 174 192 195).length=122:=by
    simp only [countedRowCode,List.length_append,List.length_map,copyBank_length,List.length_take]
    rfl
  have ret : (promotionSampleReturn pre).length=pre.length+126:=by rw [promotionSampleReturn,List.length_append,four,sampler]
  refine ⟨four,ret,?_⟩
  rw [promotionSampleExit,List.length_append,ret];rfl

theorem promote_packed_starts (pre post : Program) : ∃ tail,promotePackedProgram pre post=pre++tail := by
  obtain ⟨_,code,_,_⟩:=promote_packed_layout pre post
  rw [code]
  let front:=promotionCapturePrefix pre++(copyBank 0 80 48).map Assignment.instr++allocateHeaderArgs.map Assignment.instr
  change ∃ tail,appendHeaderFromCount front _=pre++tail
  simp only [appendHeaderFromCount,front,promotionCapturePrefix,List.append_assoc]
  exact ⟨_,rfl⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingBank -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport Dispatch

theorem bank_cut {S : Type} (fs : PatternBank S) (x : ℕ) (tail : TrainingEvents) :
    let packet:=packetSweep fs (some (.raw x))
    flatSequence fs (.leaf (.one (.sym x)) :: .done (.raw x) :: tail)=
      .leaf (.one (.sym x)) :: (packet.2.trace++flatSequence packet.1 tail) := by
  let append:=fun (s : TrainingEvents) (e : LevelEvent LeafItem Label)=> s++[e]
  have collect (es ys : TrainingEvents) : es.foldl append ys=ys++es := by
    induction es generalizing ys with
    | nil => simp
    | cons e es ih => simp [append,ih,List.append_assoc]
  have full:=sweep_correct append fs [] (.leaf (.one (.sym x)) :: .done (.raw x) :: tail)
  change (sweepHandler.feed append (sweep append fs (some (.raw x)) _).1
    (sweep append fs (some (.raw x)) _).2 tail).2=_ at full
  rw [packet_sweep,sweep_correct,collect,collect,collect] at full
  simpa [sweepHandler,append,List.append_assoc] using full.symm

private theorem lemma92TrainingBank_bank_append {S : Type} (fs gs : PatternBank S) (es : TrainingEvents) :
    flatSequence (fs++gs) es=flatSequence gs (flatSequence fs es) := by
  induction fs generalizing es with
  | nil => rfl
  | cons f fs ih => exact ih _

theorem training_cut {S : Type} {p : ℕ} (install : RowInstaller S) (a : ZMod p)
    (state : TrainingState S p) (x : ℕ) (tail : TrainingEvents) :
    trainingView install a (trainingTick install a state x) tail=
      trainingView install a state (.leaf (.one (.sym x)) :: .done (.raw x) :: tail) := by
  cases state with
  | finished v => rfl
  | reading fs rows t =>
    obtain ⟨fsEq,dis⟩:=train_sweep_discover a fs t.probe t.digest x
      (flatSequence (packetSweep fs (some (.raw x))).1 tail)
    cases hflag : (trainSweep a fs t.probe t.digest x).2.2.2 with
    | false =>
      simp only [hflag,Bool.false_eq_true,if_false] at dis
      cases hf : t.fuel <;>
        simp only [trainingTick,hflag,Bool.false_eq_true,if_false,trainingView,hf,bank_cut,batchTraining,fsEq,dis]
    | true =>
      simp only [hflag,if_true] at dis
      cases hf : t.fuel <;> cases hq : (trainSweep a fs t.probe t.digest x).2.1 <;>
        simp only [trainingTick,hflag,if_true,hf,hq,trainingView,bank_cut,batchTraining,dis,fsEq,lemma92TrainingBank_bank_append]

private theorem lemma92TrainingBank_flat_empty {S : Type} (fs : PatternBank S) : flatSequence fs []=[] := by
  induction fs with
  | nil => rfl
  | cons f fs ih => exact ih

theorem training_one_pass {S : Type} {p : ℕ} (install : RowInstaller S) (a : ZMod p)
    (state : TrainingState S p) (xs : List ℕ) :
    afterTraining (xs.foldl (trainingTick install a) state)=trainingView install a state (trainingWords xs) := by
  induction xs generalizing state with
  | nil =>
    cases state with
    | finished v => rfl
    | reading fs rows t =>
      change _=batchTraining install a _ _ _ _ _ _ (flatSequence fs [])
      rw [lemma92TrainingBank_flat_empty]
      cases hf : t.fuel <;> simp [batchTraining,discoverDigest,afterTraining]
  | cons x xs ih =>
    exact (ih (trainingTick install a state x)).trans (training_cut install a state x (trainingWords xs))

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionTrainingAdvance -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

set_option maxRecDepth 6800
set_option maxHeartbeats 1600000

theorem sampled_training_sites (pre post : Program) :
    let Q:=sampledTrainingProgram pre post
    let A:=savedPromotionPrefix pre
    A.length=pre.length+7 ∧ (∀ r<7,Q[pre.length+r]?=savePromotionTop[r]?.map Assignment.instr) ∧
    (∀ r<20,Q[A.length+2761+r]?=advancePromotionTop[r]?.map Assignment.instr) := by
  intro Q A
  have len : A.length=pre.length+7:=by rw [show A=savedPromotionPrefix pre from rfl,savedPromotionPrefix,List.length_append];rfl
  have start : ∃ tail,Q=pre++savePromotionTop.map Assignment.instr++tail:=by
    obtain ⟨tail,h⟩:=promote_packed_starts (promotionSampleExit A) (advancePromotionTop.map Assignment.instr++post)
    simp only [promotionSampleExit,promotionSampleReturn,promotionSampleEntry,A,savedPromotionPrefix,List.append_assoc] at h
    refine ⟨savePromotionCursorOps.map Assignment.instr++countedRowCode (promotionSampleEntry A).length 174 192 195++
      promotionCopyCursorOps.map Assignment.instr++tail,?_⟩
    simpa only [Q,sampledTrainingProgram,sampledPromotionProgram,promotionSampleExit,promotionSampleReturn,
      promotionSampleEntry,A,savedPromotionPrefix,List.append_assoc] using h
  obtain ⟨more,first⟩:=start
  let front:=sampledPromotionProgram A []
  have full : Q=front++advancePromotionTop.map Assignment.instr++post:=by
    simp only [Q,sampledTrainingProgram,A,front,sampledPromotionProgram,promotePackedProgram,List.append_nil,List.append_assoc]
  have endPos : front.length=A.length+2761:=by
    let E:=promotionSampleExit A
    have packLen (e : ℕ) : (scannedParentCode e).length=2281:=rfl
    simp only [front,sampledPromotionProgram,promotePackedProgram,List.length_append,List.length_nil,Nat.add_zero,packLen,
      promotion_scanner_length,(promotion_sample_lengths A).2.2]
  refine ⟨len,?_,?_⟩
  · intro r hr
    rw [first]
    simpa only [List.getElem?_map] using inline_append pre (savePromotionTop.map Assignment.instr) more r hr
  · intro r hr
    rw [←endPos,full]
    simpa only [List.getElem?_map] using inline_append front (advancePromotionTop.map Assignment.instr) post r hr

attribute [local irreducible] DynBrooks.run
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstPublicParent -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2300000 in
theorem first_public_parent_layout (finish : ℕ) (post : Program) :
    let Q:=firstPublicParentProgram finish post
    FirstCounterSite Q 3180 ∧ ∀ i,Q[3284+i]?=post[i]? := by
  intro Q
  let e:=3180
  have get : ∀ i,Q[e+i]?=(firstParentCode e++post)[i]? :=
    (first_public_digest_layout finish (firstParentCode 3180++post)).2
  have len : (firstParentCode e).length=104 := rfl
  have inside (i : ℕ) (hi : i<104) : Q[e+i]?=(firstParentCode e)[i]? :=
    (get i).trans (List.getElem?_append_left (len.symm ▸ hi))
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro i hi;rw [inside i (by omega)];interval_cases i <;> rfl
  · apply parent_loop_layout
    intro i hi
    rw [show 3180+9+i=e+(9+i) by dsimp [e];omega,inside (9+i) (by omega)]
    have take : 9+i<9+(parentLoopCode (e+9)).length := by change 9+i<9+78;omega
    unfold firstParentCode
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by change 9≤9+i;omega),
      show 9+i-(parentStartOps.map Assignment.instr).length=i by change 9+i-9=i;omega,
      List.getElem?_append_left (by change i<78;exact hi)]
  · intro i hi;rw [show 3180+87+i=e+(87+i) by dsimp [e];omega,inside (87+i) (by omega)]
    interval_cases i <;> rfl
  · intro i hi;rw [show 3180+98+i=e+(98+i) by dsimp [e];omega,inside (98+i) (by omega)]
    interval_cases i <;> rfl
  · intro i
    rw [show 3284+i=e+(104+i) by dsimp [e];omega,get,
      List.getElem?_append_right (by rw [len];omega),len,Nat.add_sub_cancel_left]

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstPublicAdvance -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

theorem first_public_advance_layout (finish nextPattern trained : ℕ) (post : Program) :
    let Q:=firstPublicAdvanceProgram finish nextPattern trained post
    (∀ i<22,Q[3284+i]?=firstTrainingReset[i]?.map Assignment.instr) ∧
    (∀ i<4,Q[3306+i]?=(patternPhaseCode nextPattern trained)[i]?) ∧ ∀ i,Q[3310+i]?=post[i]? := by
  intro Q
  let body:=firstTrainingReset.map Assignment.instr
  let branch:=patternPhaseCode nextPattern trained
  have get : ∀ i,Q[3284+i]?=(body++branch++post)[i]? := (first_public_parent_layout finish _).2
  have bsize : body.length=22 := rfl
  have bsz : (body++branch).length=26 := by rw [List.length_append,bsize];rfl
  constructor
  · intro i hi
    rw [get,List.append_assoc,List.getElem?_append_left (bsize.symm ▸ hi),List.getElem?_map]
  constructor
  · intro i hi
    rw [show 3306+i=3284+(22+i) by omega,get,List.getElem?_append_left (bsz.symm ▸ (by omega : 22+i<26)),
      List.getElem?_append_right (by rw [bsize];omega),bsize,Nat.add_sub_cancel_left]
  · intro i
    rw [show 3310+i=3284+(26+i) by omega,get,List.getElem?_append_right (by rw [bsz];omega),
      bsz,Nat.add_sub_cancel_left]

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassLayout -/
section
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem lock_allocator_placed (pre post : Program) :
    LockAllocatorAt (pre++lockAllocatorCode pre.length++post) pre.length := by
  let e:=pre.length
  let Q:=pre++lockAllocatorCode e++post
  have get (i : ℕ) (hi : i<51) : Q[e+i]?=(lockAllocatorCode e)[i]? :=
    inline_append pre _ post i (by exact hi)
  change LockAllocatorAt Q e
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [get i (by omega)]
    interval_cases i <;> rfl
  · intro i hi
    change i<6 at hi
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases i <;> rfl
  · intro i hi
    rw [show e+2+6+i=e+(8+i) by omega,get _ (by omega)]
    interval_cases i <;> rfl
  · intro i hi
    change i<4 at hi
    rw [show e+2+15+i=e+(17+i) by omega,get _ (by omega)]
    interval_cases i <;> rfl
  · intro i hi
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases i <;> rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow MeasureTheory

theorem pattern_promotion_sites (pre post : Program) (stay : ℕ) :
    let Q:=patternPromotionProgram pre post stay
    let e:=pre.length
    (∀ i< trainingDoneOps.length,Q[e+i]?=trainingDoneOps[i]?.map Assignment.instr) ∧
    (∀ i<3,Q[e+trainingDoneOps.length+i]?=(trainingLockCode stay (e+19))[i]?) ∧
    LockAllocatorAt Q (e+19) ∧ (lockSamplerPrefix pre stay).length=e+70 := by
  intro Q e
  let S:=lockSamplerPrefix pre stay
  let A:=savedPromotionPrefix S
  let H:=promotionSampleExit A
  obtain ⟨suffix,eqn⟩:=promote_packed_starts H (advancePromotionTop.map Assignment.instr++post)
  change Q=H++suffix at eqn
  have ext : ∃ more,Q=S++more:=by
    rw [eqn];simp only [H,A,promotionSampleExit,promotionSampleReturn,promotionSampleEntry,savedPromotionPrefix,List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨more,ext⟩:=ext
  let F:=lockCallbackPrefix pre stay
  have flen : F.length=e+19:=by
    simp only [F,lockCallbackPrefix,List.length_append,List.length_map];rfl
  have slen : S.length=e+70:=by
    rw [show S=F++lockAllocatorCode (e+19) from rfl,List.length_append,flen];rfl
  have inc : Q=F++lockAllocatorCode (e+19)++more:=ext
  have one := lock_allocator_placed F more
  rw [flen,←inc] at one
  refine ⟨?_,?_,one,slen⟩
  · intro i hi
    rw [inc]
    simpa only [F,lockCallbackPrefix,e,List.append_assoc,List.getElem?_map] using
      (inline_append pre (trainingDoneOps.map Assignment.instr)
        (trainingLockCode stay (e+19)++lockAllocatorCode (e+19)++more) i (by simpa only [List.length_map] using hi))
  · intro i hi
    rw [inc]
    have h:=inline_append (pre++trainingDoneOps.map Assignment.instr) (trainingLockCode stay (e+19))
      (lockAllocatorCode (e+19)++more) i (by exact hi)
    simpa only [F,lockCallbackPrefix,e,List.append_assoc,List.length_append,List.length_map] using h

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineReportReplay -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof

variable {Item δ β : Type*}

private theorem lemma92OnlineReportReplay_forward_append (u v marker : Label) (c : ℕ) (item : Item) (q : TriggerState c)
    (r : Fin (c+2)) (pre rest : List (LevelEvent Item Label)) :
    let s := (pre.filterMap LevelEvent.done?).foldl (padNext u v c) (q,r)
    padForward u v marker c item q r (pre++rest) =
      padForward u v marker c item q r pre ++ padForward u v marker c item s.1 s.2 rest := by
  induction pre generalizing q r with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | leaf a => simpa [padForward] using congrArg (List.cons (.leaf a)) (ih q r)
    | done a =>
      simp only [List.cons_append,padForward,LevelEvent.done_cons_done,List.foldl_cons,List.append_assoc]
      rw [ih]
      cases h : triggerHit u v c q a <;> simp [padNext,padEmit,h]

private theorem lemma92OnlineReportReplay_replay_padded (u v marker : Label) (c : ℕ) (item : Item) (q : TriggerState c)
    (r : Fin (c+2)) (pre : List (LevelEvent Item Label)) :
    (padForward u v marker c item q r pre).filterMap LevelEvent.done? =
    (padForward u v marker c item q r ((pre.filterMap LevelEvent.done?).map LevelEvent.done)).filterMap
      LevelEvent.done? := by
  induction pre generalizing q r with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | leaf a => simpa [padForward] using ih q r
    | done a => simp [padForward,List.filterMap_append,ih]

theorem resume_exact (u v marker : Label) (c : ℕ) (item : Item) (first : Bool)
    (init : δ) (step : δ → Label → δ) (finish : δ → β)
    (pre rest : List (LevelEvent Item Label)) :
    let before:=runLevel u v marker c item first init step finish pre
    let after:=resumeAfter u v marker c item first init step finish (pre.filterMap LevelEvent.done?) rest
    runLevel u v marker c item first init step finish (pre++rest)=(before.1++after.1,after.2) := by
  let q:=triggerStart c first; let r:=padResidue c (-1)
  let pp:=padForward u v marker c item q r pre
  let gg:=(groupFeed c (init,false) (groupBitStep step) (fun d=>(finish d.1,d.2))
    (c+1) (init,false) pp)
  have st:=congrArg Prod.snd (groupFeed_completions c (init,false) (groupBitStep step)
    (fun d=>(finish d.1,d.2)) (c+1) (init,false) pp)
  change gg.2=(groupLabels _ _ _ _ _ _ (pp.filterMap LevelEvent.done?)).2 at st
  have eqn:=lemma92OnlineReportReplay_replay_padded u v marker c item q r pre
  change pp.filterMap LevelEvent.done?=_ at eqn
  rw [eqn] at st
  unfold runLevel resumeAfter
  rw [lemma92OnlineReportReplay_forward_append,groupFeed_append]
  dsimp only
  change (gg.1++(groupFeed _ _ _ _ gg.2.1 gg.2.2 _).1,
    (groupFeed _ _ _ _ gg.2.1 gg.2.2 _).2)=_
  rw [st]

end ExactPatternStream.OnlineReport
end

/- Stage.PatternPassPromotion -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow

theorem PatternPassStorage.frame_exact {σ w j : ℕ} {P T : List (Fin σ)} {seed : Seeds σ P.length} {a c : Config w}
    {payload : ℕ→List Bool} {initial : ℕ→ℕ} (h : PatternPassStorage P T seed j a payload initial)
    (eq : ∀ r, r=14 ∨ r=75 ∨ r=141 ∨ r=171 ∨ r=192 ∨ r=193 ∨ r=194 ∨ r=202 ∨ r=203 ∨ r=205 ∨ 327≤ r ∧ r≤339 ∨ 512≤ r → c.mem r=a.mem r) : PatternPassStorage P T seed j c payload initial := by
  have wide : 512≤(a.mem 328).toNat:=by rw [h.base];exact (Nat.le_add_right _ _).trans (Nat.le_succ _)
  have bits (x : ℕ) : readBit c.mem (a.mem 328).toNat x=readBit a.mem (a.mem 328).toNat x:=by
    have hi : 512≤(a.mem 328).toNat+x/w:=wide.trans (Nat.le_add_right ..)
    rw [readBit,eq _ (by omega)];rfl
  refine ⟨(congrArg BitVec.toNat (eq 327 (by decide))).trans h.word,
    (congrArg BitVec.toNat (eq 328 (by decide))).trans h.base,
    (congrArg BitVec.toNat (eq 329 (by decide))).trans h.firstFree,
    (congrArg BitVec.toNat (eq 330 (by decide))).trans h.label,
    (congrArg BitVec.toNat (eq 331 (by decide))).trans h.slot,
    (congrArg BitVec.toNat (eq 14 (by decide))).trans h.level,
    (congrArg BitVec.toNat (eq 171 (by decide))).trans h.alphabet,
    (congrArg BitVec.toNat (eq 141 (by decide))).trans h.hash,
    (congrArg BitVec.toNat (eq 75 (by decide))).trans h.size,
    (congrArg BitVec.toNat (eq 192 (by decide))).trans h.prime,
    (congrArg BitVec.toNat (eq 193 (by decide))).trans h.block,
    (congrArg BitVec.toNat (eq 194 (by decide))).trans h.pack,(eq 337 (by decide)).trans h.rootBits,
    (eq 338 (by decide)).trans h.precision,(eq 339 (by decide)).trans h.rootTerm,h.lengths,?_,?_,?_⟩
  · rw [eq 328 (by decide)]
    intro r hr
    exact (bits (0+r)).trans (h.image r hr)
  · rw [eq 329 (by decide),eq 328 (by decide)]
    intro r hr;exact (bits r).trans (h.fresh r hr)
  · rw [eq 194 (by decide),eq 328 (by decide)]
    exact h.sampler.frame (fun r hr=> eq r (by omega))

theorem PatternPassStorage.frame {σ w j : ℕ} {P T : List (Fin σ)} {seed : Seeds σ P.length} {a c : Config w}
    {payload : ℕ→List Bool} {initial : ℕ→ℕ} (h : PatternPassStorage P T seed j a payload initial)
    (eq : ∀ r, r=14 ∨ r=75 ∨ r=141 ∨ r=171 ∨ r=192 ∨ r=193 ∨ r=194 ∨ r=202 ∨ r=203 ∨ r=205 ∨ 327≤ r → c.mem r=a.mem r) : PatternPassStorage P T seed j c payload initial := h.frame_exact (fun r hr=> eq r (by omega))

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassBootstrap -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SeedRow

set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

theorem pattern_bootstrap_length (e : ℕ) : (patternBootstrapCode e).length=199 := by
  simp only [patternBootstrapCode,List.length_append,List.length_map,copyBank_length,parameterLogCode,parameterLogsCode,List.length_take]
  rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternateLoopProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

set_option maxRecDepth 32000
set_option maxHeartbeats 2000000

theorem first_public_advance_append (noChange nextPattern trained : ℕ) (a b : Program) :
    firstPublicAdvanceProgram noChange nextPattern trained (a++b) =
      firstPublicAdvanceProgram noChange nextPattern trained a ++ b := by
  simp only [firstPublicAdvanceProgram,firstPublicParentProgram,firstPublicDigestProgram,firstPublicReadbackProgram,
    firstPublicRecordProgram,firstAdaptiveProgram,List.append_assoc]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem first_public_advance_length (noChange nextPattern trained : ℕ) (a : Program) :
    (firstPublicAdvanceProgram noChange nextPattern trained a).length=3310+a.length := by
  simp only [firstPublicAdvanceProgram,firstPublicParentProgram,firstPublicDigestProgram,firstPublicReadbackProgram]
  rw [first_public_record_snoc,List.length_append,first_public_record_length]
  have readback : (firstReadbackCode 898).length=96 := by
    simp only [firstReadbackCode,List.length_append,List.length_map,List.length_take];rfl
  have long : (scannedLearnedCode 1042).length=2138 := by decide
  have digest : (firstDigestCode 994).length=2186 := by
    simp only [firstDigestCode,List.length_append,List.length_map,show 994+48=1042 from rfl,long]
    rfl
  have parent : (firstParentCode 3180).length=104 := rfl
  have reset : (firstTrainingReset.map Assignment.instr).length=22 := rfl
  have branch : (patternPhaseCode nextPattern trained).length=4 := rfl
  simp only [List.length_append,readback,digest,parent,reset,branch]
  omega

theorem sampled_training_suffix (pre post : Program) (i : ℕ) :
    (sampledTrainingProgram pre post)[pre.length+2788+i]?=post[i]? := by
  let A:=savedPromotionPrefix pre
  let front:=sampledPromotionProgram A []
  have endPos : front.length=A.length+2761:=by
    have scan (e : ℕ) : (scannedParentCode e).length=2281:=rfl
    simp only [front,sampledPromotionProgram,promotePackedProgram,List.length_append,List.length_nil,Nat.add_zero,scan,
      promotion_scanner_length,(promotion_sample_lengths A).2.2]
  have full : sampledTrainingProgram pre post=(front++advancePromotionTop.map Assignment.instr)++post:=by
    simp only [sampledTrainingProgram,A,front,sampledPromotionProgram,promotePackedProgram,List.append_nil,List.append_assoc]
  have len : (front++advancePromotionTop.map Assignment.instr).length=pre.length+2788:=by
    rw [List.length_append,endPos,show A.length=pre.length+7 from (sampled_training_sites pre post).1]
    rfl
  rw [full,List.getElem?_append_right (by rw [len];omega),len,Nat.add_sub_cancel_left]

set_option maxRecDepth 32000
set_option maxHeartbeats 2000000

end ExactPatternStream.ImplementationProof
end

/- Stage.PublicPatternCodeSites -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory
set_option maxRecDepth 32000
set_option maxHeartbeats 2000000

theorem public_pattern_loop_layout (noChange : ℕ) (sweep cacheInit text : Program) (rawExit : Option ℕ := none) :
    let callback:=3312+sweep.length
    let dispatch:=callback+2858
    let setup:=dispatch+4
    let trained:=setup+cacheInit.length+1
    let Q:=publicPatternLoop noChange sweep cacheInit text rawExit
    (∃ tail,Q=firstPublicAdvanceProgram noChange setup (rawExit.getD trained) (trainingInputCode++sweep++tail)) ∧
    (∀ i < 2,Q[3310+i]?=trainingInputCode[i]?) ∧
    (∀ i < sweep.length,Q[3312+i]?=sweep[i]?) ∧
    (∀ i< trainingDoneOps.length,Q[callback+i]?=trainingDoneOps[i]?.map Assignment.instr) ∧
    (∀ i<3,Q[callback+trainingDoneOps.length+i]?=(trainingLockCode dispatch (callback+19))[i]?) ∧
    LockAllocatorAt Q (callback+19) ∧
    (∀ i<4,Q[dispatch+i]?=(patternPhaseCode 3310 trained)[i]?) ∧
    (∀ i< cacheInit.length,Q[setup+i]?=cacheInit[i]?) ∧
    Q[setup+cacheInit.length]?=some (.jmp 3310) ∧
    ∀ i,Q[trained+i]?=text[i]? := by
  intro callback dispatch setup trained Q
  let pre:=firstPublicAdvanceProgram noChange setup (rawExit.getD trained) (trainingInputCode++sweep)
  let phase:=patternPhaseCode 3310 trained
  let post:=phase++cacheInit++[Instr.jmp 3310]++text
  let S:=lockSamplerPrefix pre dispatch
  let A:=savedPromotionPrefix S
  let H:=promotionSampleExit A
  obtain ⟨tail,h⟩:=promote_packed_starts H (advancePromotionTop.map Assignment.instr++post)
  change Q=H++tail at h
  have ext : ∃ suffix,Q=pre++suffix:=by
    rw [h]
    simp only [H,A,S,promotionSampleExit,promotionSampleReturn,promotionSampleEntry,savedPromotionPrefix,
      lockSamplerPrefix,lockCallbackPrefix,List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨suffix,ext⟩:=ext
  have boot : Q=firstPublicAdvanceProgram noChange setup (rawExit.getD trained) (trainingInputCode++sweep++suffix):=
    ext.trans (first_public_advance_append ..).symm
  have head (i : ℕ) : Q[3310+i]?=(trainingInputCode++sweep++suffix)[i]? := by
    rw [boot];exact (first_public_advance_layout ..).2.2 i
  have size : pre.length=callback := by
    rw [show pre=firstPublicAdvanceProgram noChange setup (rawExit.getD trained) _ from rfl,first_public_advance_length,List.length_append]
    change 3310+(2+sweep.length)=3312+sweep.length
    omega
  obtain ⟨done,lock,allocator,entry⟩:=pattern_promotion_sites pre post dispatch
  have get (i : ℕ) : Q[dispatch+i]?=post[i]? := by
    have eq:=sampled_training_suffix S post i
    change S.length=pre.length+70 at entry
    change Q[S.length+2788+i]?=post[i]? at eq
    have idx : dispatch=S.length+2788:=by dsimp only [dispatch];rw [entry,size]
    exact (congrArg (fun a=> Q[a+i]?) idx).trans eq
  have plen : phase.length=4 := rfl
  have inSize : trainingInputCode.length=2 := rfl
  change (∀ i< trainingDoneOps.length,Q[pre.length+i]?=trainingDoneOps[i]?.map Assignment.instr) at done
  change (∀ i<3,Q[pre.length+trainingDoneOps.length+i]?=(trainingLockCode dispatch (pre.length+19))[i]?) at lock
  change LockAllocatorAt Q (pre.length+19) at allocator
  rw [size] at done lock allocator
  refine ⟨⟨suffix,boot⟩,?_,?_,done,lock,allocator,?_,?_,?_,?_⟩
  · intro i hi
    rw [head,List.append_assoc,List.getElem?_append_left (inSize.symm ▸ hi)]
  · intro i hi
    rw [show 3312+i=3310+(2+i) by omega,head,List.append_assoc,List.getElem?_append_right (by rw [inSize];omega),
      inSize,Nat.add_sub_cancel_left,List.getElem?_append_left hi]
  · intro i hi
    rw [get]
    simp only [post,List.append_assoc,List.getElem?_append_left (plen.symm ▸ hi)]
    rfl
  · intro i hi
    rw [show setup+i=dispatch+(4+i) by dsimp [setup];omega,get]
    simp only [post,List.append_assoc,List.getElem?_append_right (by rw [plen];omega : phase.length≤4+i),
      plen,Nat.add_sub_cancel_left,List.getElem?_append_left hi]
  · rw [show setup+cacheInit.length=dispatch+(4+cacheInit.length) by dsimp [setup];omega,get]
    simp only [post,List.append_assoc,List.getElem?_append_right (by rw [plen];omega : phase.length≤4+cacheInit.length),
      plen,Nat.add_sub_cancel_left,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  · intro i
    rw [show trained+i=dispatch+(4+(cacheInit.length+(1+i))) by dsimp [trained,setup];omega,get]
    simp only [post,List.append_assoc,List.getElem?_append_right (by rw [plen];omega : phase.length≤4+(cacheInit.length+(1+i))),
      plen,Nat.add_sub_cancel_left,List.getElem?_append_right (Nat.le_add_right cacheInit.length (1+i))]
    rw [show 1+i=i+1 by omega]
    rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.PublicPatternLoopLayout -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory
attribute [local irreducible] publicPatternLoop DynBrooks.run
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

theorem public_pattern_loop_next {σ w j : ℕ} (P T : List (Fin σ)) (ω : Tape w)
    (noChange : ℕ) (sweep cacheInit text : Program) (before : j+1< P.length)
    (fit : 2*P.length<2^w) (c b : Config w) (rawExit : Option ℕ := none) :
    let Q:=publicPatternLoop noChange sweep cacheInit text rawExit
    let dispatch:=3312+sweep.length+2858
    streamState Q P T ω j=some c →
    Reach Q ω (feed c [(streamWords P T).getD j 0]) b →
    PatternEpochEntry b dispatch (P.length-j) →
    ∃ z,streamState Q P T ω (j+1)=some z ∧ z.pc=3310 ∧ z.input=[] ∧ z.output=[] ∧
      z.coinPos=b.coinPos ∧ (z.mem 172).toNat=P.length-(j+1) ∧
      (∀ r,r≠172 → r≠173 → z.mem r=b.mem r) ∧ z.written=insert 173 (insert 172 b.written) := by
  intro Q dispatch atC reached entry
  let remaining:=P.length-j
  have notLast : remaining≠1 := by dsimp [remaining];omega
  have layout:=public_pattern_loop_layout noChange sweep cacheInit text rawExit
  have raw:=layout.2.1 0 (by decide)
  have read : Q[3310]?=some (.read 18):=raw
  have phase:=layout.2.2.2.2.2.2.1
  obtain ⟨pc,left,ins,outs,coins,keep,written⟩:=pattern_phase_dispatch phase ω b entry.pc entry.unit remaining
    entry.count (by dsimp [remaining];omega) (by dsimp [remaining];omega)
  let steps:=if remaining=1 then 3 else 4
  let z:=run Q ω b steps
  change z.pc=(if remaining=1 then _ else 3310) at pc
  have loc : z.pc=3310 := by simpa only [if_neg notLast] using pc
  have inputs : z.input=[] := ins.trans entry.empty
  have done : IsCompleted Q z:=⟨⟨18,loc.symm ▸ read⟩,inputs⟩
  have complete:= (complete_iff Q ω _ z).mpr ⟨done,reached.trans ⟨steps,rfl⟩⟩
  exact ⟨z,by rw [streamState,atC,Option.bind_some,complete],loc,inputs,outs.trans entry.silent,coins,
    left.trans (by dsimp [remaining];omega),keep,written⟩

theorem public_trained_bootstrap_sites (noChange : ℕ) (sweep text : Program) (rawExit : Option ℕ := none) :
    let setup:=(3312+sweep.length)+2858+4
    let Q:=publicTrainedLoop noChange sweep text rawExit
    (∀ i<199,Q[setup+i]?=(patternBootstrapCode setup)[i]?) ∧
      Q[setup+199]?=some (.jmp 3310) ∧ Q[3310]?=some (.read 18) ∧
      ∀ i,Q[(setup+200)+i]?=text[i]? := by
  intro setup Q
  have h:=public_pattern_loop_layout noChange sweep (patternBootstrapCode setup) text rawExit
  rcases h with ⟨_,reader,_,_,_,_,_,init,back,tail⟩
  have len:=pattern_bootstrap_length setup
  change Q[setup+(patternBootstrapCode setup).length]?=some (.jmp 3310) at back
  change (∀ i,Q[setup+(patternBootstrapCode setup).length+1+i]?=text[i]?) at tail
  refine ⟨fun i hi=> init i (len.symm ▸ hi),?_,reader 0 (by decide),?_⟩
  · exact (congrArg (fun n=> Q[setup+n]?) len.symm).trans back
  · have target : setup+(patternBootstrapCode setup).length+1=setup+200:=by rw [len]
    intro i
    exact (congrArg (fun n=> Q[n+i]?) target.symm).trans (tail i)

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionReset -/
section
namespace ExactPatternStream.ImplementationProof

private theorem lemma92PromotionReset_repeat_symbol {I D B : Type} (u v marker : Label) (different : u≠v) (c : ℕ) (item : I)
    (init : D) (step : D→Label→D) (finish : D→B) (q : TriggerState c) (r n : ℕ)
    (d : D) (bit : Bool) (tail : List (LevelEvent I Label)) :
    fusedRead u v marker c item init step finish q (n+r) (d,bit)
      (List.replicate n (.done u)++tail)=
    fusedRead u v marker c item init step finish ((fun z=> triggerRead u c z u)^[n] q) r
      (((fun z=> step z u)^[n]) d,if n=0 then bit else false) tail := by
  have miss (s : TriggerState c) : triggerHit u v c s u=false := by simp [triggerHit,different]
  induction n generalizing q d bit with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,show n+1+r=(n+r)+1 by omega]
    rw [fusedRead,miss]
    change fusedRead u v marker c item init step finish (triggerRead u c q u) (n+r)
      (step d u,false) (List.replicate n (.done u)++tail)=_
    rw [ih]
    simp [Function.iterate_succ_apply]

theorem promotion_reset {I D B : Type} (head u v marker : Label) (c : ℕ) (pos : 0< c)
    (different : u≠v) (item : I) (init : D) (step : D→Label→D) (finish : D→B)
    (tail : List (LevelEvent I Label)) :
    let trigger:=((fun q=> triggerRead u c q u)^[c]) (triggerRead u c (triggerStart c false) head)
    let source:=((fun q=> step q u)^[c]) (step init head)
    fusedRead u v marker c item init step finish (triggerStart c false) (c+1) (init,false)
      (.done head :: (List.replicate c (.done u) ++ .done v :: tail)) =
      .done (finish (step source v),triggerHit u v c trigger v) ::
        fusedRead u v marker c item init step finish (0,alphaOf v) (c+1) (init,false) tail := by
  have h0 : triggerHit u v c (triggerStart c false) head=false := by
    simp [triggerHit,triggerStart,Nat.not_le.mpr pos]
  have reset (s : TriggerState c) : triggerRead u c s v=(0,alphaOf v) := by
    simp [triggerRead,Ne.symm different]
  let q:=triggerRead u c (triggerStart c false) head
  let q':=((fun z=> triggerRead u c z u)^[c]) q
  let z:=((fun s=> step s u)^[c]) (step init head)
  have copies:=lemma92PromotionReset_repeat_symbol u v marker different c item init step finish q 0 c (step init head) false
    (.done v::tail)
  simp only [Nat.add_zero,ite_self] at copies
  dsimp only
  rw [fusedRead,h0]
  change fusedRead u v marker c item init step finish q c (step init head,false)
    (List.replicate c (.done u)++ .done v ::tail)=_
  rw [copies]
  change fusedRead u v marker c item init step finish q' 0 (z,false) (.done v::tail)=
    .done (finish (step z v),triggerHit u v c q' v) :: _
  rw [fusedRead,reset]
  cases h : triggerHit u v c q' v <;> rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.ReaderLane -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch
variable {I : Type}

private theorem lemma92ReaderLane_packet_map_reader (item : I) {D : Type} (p : FusedPacket D Label) :
    (p.events item).map (LevelEvent.mapDone Prod.fst)=
    List.replicate p.padding (.leaf item)++(p.complete.map Prod.fst).toList.map LevelEvent.done := by
  cases p with
  | mk n x r d => cases x <;> simp [FusedPacket.events,LevelEvent.mapDone]

theorem reader_lane {D : Type} (u v marker : Label) (c : ℕ) (item : I)
    (init : D) (step : D→Label→D) (finish : D→Label)
    (q : TriggerState c) (r : ℕ) (d : D) (bit : Bool) (es : List (LevelEvent I Label)) :
    (events singleFlat (readerStage u v marker c item init step finish (packReader q r d)) es).2=
      (fusedRead u v marker c item init step finish q r (d,bit) es).map (LevelEvent.mapDone Prod.fst) := by
  induction es generalizing q r d bit with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | leaf x =>
      simpa only [events,singleFlat,fusedRead,List.map_cons,LevelEvent.mapDone,List.singleton_append] using
        congrArg (List.cons (LevelEvent.leaf (α:=Label) x)) (ih q r d bit)
    | done a =>
      let p:=fusedPacket c init step finish marker a (triggerHit u v c q a) r d
      let q':=triggerRead u c q a
      have decode : (⟨q.1.val%(c+2),Nat.mod_lt _ (by omega)⟩ : Fin (c+2))=q.1 :=
        Fin.ext (Nat.mod_eq_of_lt q.1.isLt)
      simp only [events,singleFlat,readerStage,packReader,decode,Prod.mk.eta,
        fusedRead,List.map_append,lemma92ReaderLane_packet_map_reader]
      exact congrArg (_ ++ ·) (ih q' p.remaining p.state.1 p.state.2)

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionLane -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport Dispatch

theorem install_after_discovery {D I : Type} (h u v marker : Label) (c : ℕ) (pos : 0< c)
    (hne : u≠v) (item : I) (init : D) (step : D→Label→D) (finish : D→Label)
    (tail : List (LevelEvent I Label)) :
    let word:=([h]++List.replicate c u)++[v]
    let start:=runLevel u v marker c item false init step finish
    let first:=((start (word.map LevelEvent.done)).1.filterMap LevelEvent.done?).head?.map Prod.fst
    first=some (discoveryParent finish step init h u c v) ∧
      (resumeAfter u v marker c item false init step finish word tail).1.map (LevelEvent.mapDone Prod.fst)=
        (events singleFlat (discoveryLane u v marker c item init step finish) tail).2 := by
  let word:=([h]++List.replicate c u)++[v]
  let pre:List (LevelEvent I Label):=word.map LevelEvent.done
  let start:=runLevel u v marker c item false init step finish
  let bit:=triggerHit u v c (((fun q=> triggerRead u c q u)^[c]) (triggerRead u c (triggerStart c false) h)) v
  let parent:=discoveryParent finish step init h u c v
  let next:=fusedRead u v marker c item init step finish (0,alphaOf v) (c+1) (init,false)
  have run (xs : List (LevelEvent I Label)) : (start (pre++xs)).1 = .done (parent,bit) :: next xs := by
    rw [show (start (pre++xs)).1=_ from (fused_level u v marker c item false init step finish _).symm]
    simpa [pre,word,List.append_assoc,parent,discoveryParent,bit,next] using
      promotion_reset h u v marker c pos hne item init step finish xs
  have single : (start pre).1=[.done (parent,bit)] := by simpa [next,fusedRead] using run []
  have seen : pre.filterMap LevelEvent.done?=word := by
    simp [pre,LevelEvent.done?,List.filterMap_map,Function.comp_def]
  have cut:=congrArg Prod.fst (resume_exact u v marker c item false init step finish pre tail)
  change (start (pre++tail)).1=(start pre).1++(resumeAfter _ _ _ _ _ _ _ _ _ _ _).1 at cut
  rw [seen,run,single,List.singleton_append] at cut
  have suffix:=List.cons.inj cut |>.2
  refine ⟨?_,?_⟩
  · change (((start pre).1.filterMap LevelEvent.done?).head?.map Prod.fst)=some parent
    rw [single];rfl
  · rw [←suffix]
    exact (reader_lane u v marker c item init step finish (0,alphaOf v) (c+1) init false tail).symm

end ExactPatternStream.ImplementationProof
end

/- Stage.FlatLane -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch
variable {I : Type}

private theorem lemma92FlatLane_unpack_work {b : ℕ} (d : Fin b→Bool) :
    (fun j : Fin b => (List.ofFn d).getD j.val false)=d := by
  funext j
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,j.isLt]

private theorem lemma92FlatLane_packet_map (item : I) {D : Type} (p : FusedPacket D Label) :
    (p.events item).map (LevelEvent.mapDone Prod.fst)=
    List.replicate p.padding (.leaf item)++(p.complete.map Prod.fst).toList.map LevelEvent.done := by
  cases p with
  | mk n x r d => cases x <;> simp [FusedPacket.events,LevelEvent.mapDone]

theorem flat_lane {b : ℕ} (u v marker : Label) (c : ℕ) (item : I)
    (init : Fin b→Bool) (step : (Fin b→Bool)→Label→(Fin b→Bool)) (finish : (Fin b→Bool)→Label)
    (q : TriggerState c) (r : ℕ) (d : Fin b→Bool) (bit : Bool) (es : List (LevelEvent I Label)) :
    (events singleFlat (laneStage u v marker c item init step finish (packLane q r d)) es).2=
      (fusedRead u v marker c item init step finish q r (d,bit) es).map (LevelEvent.mapDone Prod.fst) := by
  induction es generalizing q r d bit with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | leaf x =>
      simpa only [events,singleFlat,fusedRead,List.map_cons,LevelEvent.mapDone,List.singleton_append] using
        congrArg (List.cons (LevelEvent.leaf (α:=Label) x)) (ih q r d bit)
    | done a =>
      let p:=fusedPacket c init step finish marker a (triggerHit u v c q a) r d
      let q':=triggerRead u c q a
      have decode : (⟨q.1.val%(c+2),Nat.mod_lt _ (by omega)⟩ : Fin (c+2))=q.1 :=
        Fin.ext (Nat.mod_eq_of_lt q.1.isLt)
      simp only [events,singleFlat,laneStage,packLane,decode,Prod.mk.eta,lemma92FlatLane_unpack_work,
        fusedRead,List.map_append,lemma92FlatLane_packet_map]
      exact congrArg (_ ++ ·) (ih q' p.remaining p.state.1 p.state.2)

end ExactPatternStream.ImplementationProof
end

/- Stage.CanonicalTrainingInstaller -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport Dispatch

theorem canonical_install_replay {σ m : ℕ} (seed : Seeds σ m) (n : ℕ)
    (row : LearnedRow) (positive : 0 < row.count) (different : row.symbol ≠ row.next)
    (tail : List TextEvent) :
    let installed := canonicalRowInstaller seed n row
    let spec := promotePattern seed n row.index row.width row.count row.head row.symbol row.next tail
    installed.2 = spec.1 ∧ flatSequence [installed.1] tail = spec.2 := by
  let e := canonicalParent σ m row.index row.count n row.symbol row.next
  let init := e.init (levelSeed seed row.index ((row.count+2)*levelBits σ m row.index))
  let finish (d : Fin e.bits→Bool) :=
    let out := e.out d
    Label.node out.1 out.2.1 out.2.2
  let item := (LeafItem.padding row.width)
  let marker := Label.marker row.index
  let q : TriggerState row.count := (0,alphaOf row.next)
  obtain ⟨head,suffix⟩ := install_after_discovery row.head row.symbol row.next marker row.count
    positive different item init e.step finish tail
  unfold canonicalRowInstaller promotePattern
  dsimp only
  constructor
  · change discoveryParent finish e.step init row.head row.symbol row.count row.next = _
    rw [show (((runLevel row.symbol row.next marker row.count item false init e.step finish
        ((([row.head]++List.replicate row.count row.symbol)++[row.next]).map LevelEvent.done)).1.filterMap
            LevelEvent.done?).head?.map Prod.fst) = _ from head]
    rfl
  · change (events singleFlat (laneStage row.symbol row.next marker row.count item init e.step finish
      (packLane q (row.count+1) init)) tail).2 = _
    rw [flat_lane (bit:=false)]
    rw [suffix]
    exact (reader_lane row.symbol row.next marker row.count item init e.step finish
      q (row.count+1) init false tail).symm

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingBankCanonical -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport Dispatch

private theorem lemma92TrainingBankCanonical_probe_legal_step (q : Probe) (x : Label) (h : lemma92TrainingBankCanonical_LegalProbe q) :
    lemma92TrainingBankCanonical_LegalProbe (probeRead q x) := by
  cases q with
  | first => trivial
  | symbol _ => simp [probeRead,lemma92TrainingBankCanonical_LegalProbe]
  | fixed _ _ _ _ => exact h
  | counting g u c =>
    by_cases same : x=u
    · simp [probeRead,same,lemma92TrainingBankCanonical_LegalProbe]
    · exact (by simpa [probeRead,same,lemma92TrainingBankCanonical_LegalProbe,ne_comm] using And.intro h same)

private theorem lemma92TrainingBankCanonical_discover_legal {p : ℕ} (a : ZMod p) (q : Probe) (d : ℕ×ZMod p)
    (xs : List TextEvent) (h : lemma92TrainingBankCanonical_LegalProbe q) : lemma92TrainingBankCanonical_LegalProbe (discoverDigest a q d xs).1.1 := by
  induction xs generalizing q d with
  | nil => exact h
  | cons e es ih =>
    cases e with
    | leaf x => exact ih _ _ h
    | done x =>
      simp only [discoverDigest]
      split
      · exact lemma92TrainingBankCanonical_probe_legal_step q x h
      · exact ih _ _ (lemma92TrainingBankCanonical_probe_legal_step q x h)

theorem canonical_batch_pattern {σ m p : ℕ} (seed : Seeds σ m) (a : ZMod p) (n fuel i w : ℕ)
    (rows : List LearnedRow) (head : Label) (es : List TextEvent) :
    let l := learnPatternFrom seed a n fuel i w head es
    (batchTraining (canonicalRowInstaller seed n) a fuel i w rows (.symbol head) (0,0) es).pattern =
      {l with layers := rows.map LearnedRow.text ++ l.layers} := by
  induction fuel generalizing i w rows head es with
  | zero =>
    have fallback : ∀ (f : ℕ) (h u : Label) (c : ℕ) (v : Label) (rest : List TextEvent),
        0=f+1 → (discoverDigest a (.symbol head) (0,0) es).1.1=.fixed h u c v →
          (discoverDigest a (.symbol head) (0,0) es).2=some rest → False := by omega
    rw [learnPatternFrom.eq_2 seed a n i w head es 0 fallback]
    simp [batchTraining,LearnedResult.pattern]
  | succ fuel ih =>
    let installer := canonicalRowInstaller seed n
    have lawful : lemma92TrainingBankCanonical_LegalProbe (discoverDigest a (.symbol head) (0,0) es).1.1 :=
      lemma92TrainingBankCanonical_discover_legal a _ _ _ trivial
    generalize r : discoverDigest a (.symbol head) (0,0) es = result at lawful
    obtain ⟨⟨probe,digest⟩,unread⟩ := result
    cases unread with
    | none =>
      have fallback : ∀ (f : ℕ) (h u : Label) (c : ℕ) (v : Label) (rest : List TextEvent),
          fuel+1=f+1 → (discoverDigest a (.symbol head) (0,0) es).1.1=.fixed h u c v →
            (discoverDigest a (.symbol head) (0,0) es).2=some rest → False := by
        intro f h u c v rest hFuel hProbe someRest
        rw [r] at someRest
        cases someRest
      rw [learnPatternFrom.eq_2 seed a n i w head es (fuel+1) fallback]
      simp [batchTraining,r,LearnedResult.pattern]
    | some rest =>
      cases probe with
      | fixed h u c v =>
        have good : 0< c ∧ u≠v := lawful
        let row : LearnedRow := ⟨i,w,h,u,c,v⟩
        obtain ⟨newHead,newTail⟩ := canonical_install_replay seed n row good.1 good.2 rest
        have pfix : (discoverDigest a (.symbol head) (0,0) es).1.1=.fixed h u c v := by rw [r]
        have psuffix : (discoverDigest a (.symbol head) (0,0) es).2=some rest := by rw [r]
        rw [learnPatternFrom.eq_1 seed a n i w head es fuel h u c v rest pfix psuffix]
        change (batchTraining installer a (fuel+1) i w rows (.symbol head) (0,0) es).pattern = _
        simp only [batchTraining,r]
        rw [ih]
        have first : (installer (⟨i,w,h,u,c,v⟩ : LearnedRow)).2 =
            (promotePattern seed n i w c h u v rest).1 := newHead
        have tail : flatSequence [(installer (⟨i,w,h,u,c,v⟩ : LearnedRow)).1] rest =
            (promotePattern seed n i w c h u v rest).2 := newTail
        simp [first,tail,LearnedRow.text,List.map_append,List.append_assoc]
      | first | symbol _ | counting _ _ _ =>
        have fallback : ∀ (f : ℕ) (h u : Label) (c : ℕ) (v : Label) (rest' : List TextEvent),
            fuel+1=f+1 → (discoverDigest a (.symbol head) (0,0) es).1.1=.fixed h u c v →
              (discoverDigest a (.symbol head) (0,0) es).2=some rest' → False := by
          intro f h u c v t hz hp ht
          rw [r] at hp
          cases hp
        rw [learnPatternFrom.eq_2 seed a n i w head es (fuel+1) fallback]
        simp [batchTraining,r,LearnedResult.pattern]

theorem canonical_training_words {σ m p : ℕ} (seed : Seeds σ m) (a : ZMod p) (n : ℕ)
    (xs : List ℕ) :
    let start : TrainingState LaneMemory p := .reading [] [] ⟨m+2,0,1,.symbol .guard,(0,0)⟩
    (afterTraining (xs.foldl (trainingTick (canonicalRowInstaller seed n) a) start)).pattern =
      learnPattern seed a n (trainingWords xs) := by
  dsimp only
  rw [training_one_pass]
  change (batchTraining (canonicalRowInstaller seed n) a (m+2) 0 1 [] (.symbol .guard) (0,0)
    (trainingWords xs)).pattern = _
  simpa [learnPattern] using canonical_batch_pattern seed a n (m+2) 0 1 [] .guard (trainingWords xs)

theorem canonical_training_pattern {σ p : ℕ} (P : List (Fin σ))
    (seed : Seeds σ P.length) (a : ZMod p) (n : ℕ) :
    let start : TrainingState LaneMemory p := .reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩
    (afterTraining ((P.map Fin.val).foldl (trainingTick (canonicalRowInstaller seed n) a) start)).pattern =
      learnPattern seed a n (rawEvents P) := by
  simpa only [trainingWords,rawEvents,List.flatMap_map,Function.comp_def] using
    canonical_training_words seed a n (P.map Fin.val)

theorem canonical_training_result {σ p : ℕ} (P T : List (Fin σ))
    (seed : Seeds σ P.length) (a : ZMod p) (hm : 1≤ P.length)
    (hmn : P.length≤ T.length) (hn : T.length≤2*P.length) :
    let start : TrainingState LaneMemory p := .reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩
    (afterTraining ((P.map Fin.val).foldl (trainingTick (canonicalRowInstaller seed T.length) a) start)).pattern =
      learnedView a (seededBuild P T seed) 0 :=
  (canonical_training_pattern P seed a T.length).trans (learnPattern_correct P T seed a hm hmn hn)

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingTerminalProbe -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

theorem raw_training_terminal_probe {σ p : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length) :
    let B := seededBuild P T seed
    let D := lvl B (topIndex B)
    let initial : TrainingState LaneMemory p := .reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩
    let z := afterTraining ((P.map Fin.val).foldl (trainingTick (canonicalRowInstaller seed T.length) a) initial)
    (z.probe,z.digest)=(discoverDigest a (.symbol (patternHead D)) (0,0) (patternTail D)).1 := by
  intro B D initial z
  let L := lvl B 0
  have root : L.i=0 ∧ L.w=1 ∧ L.P=.base .guard false::(rawStr P).map (fun x=> ParseTree.base (.sym x) true)
      ∧ L.stackP=[] := by
    dsimp only [L,B,seededBuild,build]
    rw [buildFrom]
    dsimp only
    split_ifs <;> exact ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨at0,w1,pat,stack⟩ := root
  have hd : patternHead L=.guard := by simp [patternHead,pat,labels,ParseTree.label,List.getD_eq_getElem?_getD]
  have tail : patternTail L=rawEvents P := by
    simp [patternTail,pat,stack,levelTrace,nodeEvents,rawEvents,nodeItems,rawStr,ParseTree.label,
      List.flatMap_map,Function.comp_def]
  have cap := (dimensions (seededF seed) (rawStr P) (rawStr T) 0 (Nat.zero_le _)).2.1
  have fromRoot := batch_terminal_probe P T seed a hm hmn hn (P.length+2) 0 (Nat.zero_le _)
    (by simpa [seededBuild,rawStr] using cap) []
  change lemma92TrainingTerminalProbe_terminalReading (batchTraining _ a (P.length+2) L.i L.w [] (.symbol (patternHead L)) (0,0) (patternTail L))=_ at fromRoot
  dsimp only [z]
  rw [training_one_pass]
  change lemma92TrainingTerminalProbe_terminalReading (batchTraining (canonicalRowInstaller seed T.length) a (P.length+2) 0 1 []
    (.symbol .guard) (0,0) (trainingWords (P.map Fin.val)))=_
  simpa only [at0,w1,hd,tail,trainingWords,rawEvents,List.flatMap_map,Function.comp_def] using fromRoot

theorem raw_training_row_count {σ p : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length) :
    let start : TrainingState LaneMemory p := .reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩
    let train := afterTraining ((P.map Fin.val).foldl (trainingTick (canonicalRowInstaller seed T.length) a) start)
    train.rows.length=topIndex (seededBuild P T seed) := by
  intro start train
  have layers := congrArg (fun v : LearnedPattern p => v.layers.length)
    (canonical_training_result P T seed a hm hmn hn)
  change train.pattern.layers.length=(learnedView a (seededBuild P T seed) 0).layers.length at layers
  simpa only [LearnedResult.pattern,learnedView,List.length_map,List.length_range',Nat.sub_zero] using layers

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingPrefixLock -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

private theorem lemma92TrainingPrefixLock_packet_size {I S : Type} (fs : List (FlatStage I S)) (carry : Option Label) :
    (packetSweep fs carry).1.length=fs.length := by
  induction fs generalizing carry with
  | nil => cases carry <;> rfl
  | cons f fs ih =>
    cases carry with
    | none => rfl
    | some v => simp only [packetSweep,List.length_cons,ih]

private theorem lemma92TrainingPrefixLock_sink_lock {p : ℕ} (a : ZMod p) (es : List TextEvent) (q : ProbeAcc p)
    (valid : q.2.2=true → q.1.locked=true) :
    (es.foldl (trainSink a) q).2.2=true → (es.foldl (trainSink a) q).1.locked=true := by
  induction es generalizing q with
  | nil => exact valid
  | cons e es ih =>
    apply ih
    cases e with
    | leaf x => exact valid
    | done x => exact id

theorem train_sweep_lock {S : Type} {p : ℕ} (a : ZMod p) (fs : PatternBank S)
    (q : Probe) (d : ℕ×ZMod p) (x : ℕ) :
    let result:=trainSweep a fs q d x
    result.1.length=fs.length ∧ (result.2.2.2=true →
      ∃ h u c v,result.2.1=.fixed h u c v) := by
  unfold trainSweep
  rw [packet_sweep]
  refine ⟨lemma92TrainingPrefixLock_packet_size ..,?_⟩
  intro locked
  have valid:=lemma92TrainingPrefixLock_sink_lock a _ (q,patternStep a d (some (.one (.sym x))),false) (by simp) locked
  generalize hh : (List.foldl (trainSink a) _ _).1=mode at valid ⊢
  cases mode <;> simp [Probe.locked] at valid ⊢

private theorem lemma92TrainingPrefixLock_sweep_flag {S : Type} {p : ℕ} (a : ZMod p) (fs : PatternBank S)
    (q : Probe) (d : ℕ×ZMod p) (x : ℕ) (openProbe : q.locked=false) :
    let r:=trainSweep a fs q d x
    r.2.1.locked=r.2.2.2 := by
  have fold (es : List TextEvent) (acc : ProbeAcc p) (ok : acc.1.locked=acc.2.2) :
      (es.foldl (trainSink a) acc).1.locked=(es.foldl (trainSink a) acc).2.2 := by
    induction es generalizing acc with
    | nil => exact ok
    | cons e es ih =>
      apply ih
      cases e with
      | leaf _ => exact ok
      | done _ => rfl
  unfold trainSweep
  rw [packet_sweep]
  exact fold _ _ openProbe

theorem training_tick_live {S : Type} {p : ℕ} (install : RowInstaller S) (a : ZMod p)
    {m used : ℕ} {state : TrainingState S p} (live : LiveTraining m used state) (x : ℕ)
    (bound : used< m) : LiveTraining m (used+1) (trainingTick install a state x) := by
  obtain ⟨fs,rows,top,rfl,size,index,fuel,prior,openProbe⟩:=live
  have ready:=train_sweep_lock a fs top.probe top.digest x
  let res:=trainSweep a fs top.probe top.digest x
  change res.1.length=fs.length ∧ (res.2.2.2=true → _) at ready
  by_cases hit : res.2.2.2=true
  · obtain ⟨h,u,c,v,mode⟩:=ready.2 hit
    change res.2.1=.fixed h u c v at mode
    obtain ⟨left,remaining⟩ : ∃ left,top.fuel=left+1 := ⟨top.fuel-1,by omega⟩
    simp only [trainingTick,←show res=trainSweep a fs top.probe top.digest x from rfl,hit,if_true,remaining,mode]
    refine ⟨_,_,_,rfl,?_,?_,?_,?_,rfl⟩ <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega
  · simp only [trainingTick,←show res=trainSweep a fs top.probe top.digest x from rfl,hit,if_false]
    exact ⟨_,_,_,rfl,ready.1.trans size,index,fuel,by omega,(lemma92TrainingPrefixLock_sweep_flag a fs top.probe top.digest x openProbe).trans (Bool.eq_false_iff.mpr hit)⟩

private theorem lemma92TrainingPrefixLock_fold_live {S : Type} {p : ℕ} (install : RowInstaller S) (a : ZMod p)
    (m : ℕ) (xs : List ℕ) (used : ℕ) (state : TrainingState S p) (live : LiveTraining m used state)
    (bound : used+xs.length≤ m) : LiveTraining m (used+xs.length) (xs.foldl (trainingTick install a) state) := by
  induction xs generalizing used state with
  | nil => simpa using live
  | cons x xs ih =>
    simp only [List.length_cons] at bound ⊢
    simpa only [List.foldl_cons,Nat.add_right_comm,Nat.add_assoc,Nat.add_left_comm] using
      ih (used+1) _ (training_tick_live install a live x (by omega)) (by omega)

theorem public_training_live {σ p : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length) (a : ZMod p) (j : ℕ) :
    let initial : TrainingState LaneMemory p := .reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩
    let state:=((P.take j).map Fin.val).foldl (trainingTick (canonicalRowInstaller seed T.length) a) initial
    LiveTraining P.length (min j P.length) state := by
  intro initial state
  have start : LiveTraining P.length 0 initial := ⟨[],[],_,rfl,rfl,rfl,by simp,by simp,rfl⟩
  simpa only [state,List.length_map,List.length_take,Nat.zero_add] using
    lemma92TrainingPrefixLock_fold_live (canonicalRowInstaller seed T.length) a P.length ((P.take j).map Fin.val) 0 initial start (by simp)

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassBootstrapSites -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SeedRow
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

private theorem lemma92PatternPassBootstrapSites_CodeAt.parts {Q xs ys : Program} {e : ℕ} (hit : lemma92PatternPassBootstrapSites_CodeAt Q e (xs++ys)) :
    lemma92PatternPassBootstrapSites_CodeAt Q e xs ∧ lemma92PatternPassBootstrapSites_CodeAt Q (e+xs.length) ys := by
  constructor
  · intro i hi
    rw [hit i (by simp;omega),List.getElem?_append_left hi]
  · intro i hi
    rw [Nat.add_assoc,hit _ (by simp;omega),List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

private theorem lemma92PatternPassBootstrapSites_at_ops {Q : Program} {e : ℕ} {xs : List Assignment}
    (h : lemma92PatternPassBootstrapSites_CodeAt Q e (xs.map Assignment.instr)) :
    ∀ i< xs.length,Q[e+i]?=xs[i]?.map Assignment.instr := by
  intro i hi
  rw [h i (by simpa using hi),List.getElem?_map]

private theorem lemma92PatternPassBootstrapSites_at_branch {Q code : Program} {e len : ℕ}
    (h : lemma92PatternPassBootstrapSites_CodeAt Q e ((code.take len).map (offsetInstr e))) (fit : len≤ code.length) :
    AtBoundary Q code e len := by
  intro i hi
  rw [h i (by simp [Nat.min_eq_left fit,hi]),List.getElem?_map,List.getElem?_take_of_lt hi]

private theorem lemma92PatternPassBootstrapSites_at_boot_log {Q : Program} {e : ℕ} {ops : List Assignment} {dst : ℕ}
    (h : lemma92PatternPassBootstrapSites_CodeAt Q e (parameterLogCode e ops dst)) : ParameterLogAt Q e ops dst := by
  unfold parameterLogCode at h
  rw [List.append_assoc] at h
  obtain ⟨prep,tail⟩:=h.parts
  simp only [List.length_map] at tail
  obtain ⟨log,store⟩:=tail.parts
  refine ⟨lemma92PatternPassBootstrapSites_at_ops prep,lemma92PatternPassBootstrapSites_at_branch log (by decide),?_⟩
  exact store 0 (by simp)

private theorem lemma92PatternPassBootstrapSites_at_boot_params {Q : Program} {e : ℕ}
    (h : lemma92PatternPassBootstrapSites_CodeAt Q e (parameterLogsCode e)) : ParameterLogsAt Q e := by
  unfold parameterLogsCode at h
  simp only [List.append_assoc] at h
  obtain ⟨one,tail₁⟩:=h.parts
  change lemma92PatternPassBootstrapSites_CodeAt Q (e+11) _ at tail₁
  obtain ⟨two,tail₂⟩:=tail₁.parts
  change lemma92PatternPassBootstrapSites_CodeAt Q (e+25) _ at tail₂
  obtain ⟨three,tail₃⟩:=tail₂.parts
  change lemma92PatternPassBootstrapSites_CodeAt Q (e+37) _ at tail₃
  obtain ⟨four,width⟩:=tail₃.parts
  change lemma92PatternPassBootstrapSites_CodeAt Q (e+50) _ at width
  exact ⟨lemma92PatternPassBootstrapSites_at_boot_log one,lemma92PatternPassBootstrapSites_at_boot_log two,lemma92PatternPassBootstrapSites_at_boot_log three,lemma92PatternPassBootstrapSites_at_boot_log four,lemma92PatternPassBootstrapSites_at_branch width (by decide)⟩

theorem pattern_bootstrap_at_of_inline {Q : Program} {e : ℕ}
    (get : ∀ i<199,Q[e+i]?=(patternBootstrapCode e)[i]?) : PatternBootstrapAt Q e := by
  have full : lemma92PatternPassBootstrapSites_CodeAt Q e (patternBootstrapCode e):=fun i hi=> get i ((pattern_bootstrap_length e) ▸ hi)
  unfold patternBootstrapCode at full
  simp only [List.append_assoc] at full
  obtain ⟨s,t1⟩:=full.parts
  have step0 : (copyBank 0 350 18).length=18 := by simp
  simp only [List.length_map,step0,Nat.add_assoc] at t1
  obtain ⟨st,t2⟩:=t1.parts
  have step1 : bootstrapStartOps.length=3 := by rfl
  simp only [List.length_map,step1,Nat.add_assoc] at t2
  obtain ⟨params,t3⟩:=t2.parts
  have step2 : (parameterLogsCode (e+21)).length=57 := by simp only [parameterLogsCode,parameterLogCode,List.length_append,List.length_map,List.length_take];rfl
  simp only [List.length_map,step2,Nat.add_assoc] at t3
  obtain ⟨arg,t4⟩:=t3.parts
  have step3 : bootstrapParamOps.length=14 := by rfl
  simp only [List.length_map,step3,Nat.add_assoc] at t4
  obtain ⟨sum,t5⟩:=t4.parts
  have step4 : (parameterLogCode (e+92) parameterSumOps 12).length=11 := by rfl
  simp only [List.length_map,step4,Nat.add_assoc] at t5
  obtain ⟨area,t6⟩:=t5.parts
  have step5 : bootstrapBaseOps.length=16 := by rfl
  simp only [List.length_map,step5,Nat.add_assoc] at t6
  obtain ⟨len,t7⟩:=t6.parts
  have step6 : (parameterLogCode (e+119) bootstrapTextLength 12).length=11 := by rfl
  simp only [List.length_map,step6,Nat.add_assoc] at t7
  obtain ⟨exp,t8⟩:=t7.parts
  have step7 : (parameterLogCode (e+130) bootstrapExponent 12).length=11 := by rfl
  simp only [List.length_map,step7,Nat.add_assoc] at t8
  obtain ⟨slot,t9⟩:=t8.parts
  have step8 : bootstrapSlotOps.length=3 := by rfl
  simp only [List.length_map,step8,Nat.add_assoc] at t9
  obtain ⟨count,t10⟩:=t9.parts
  have step9 : (parameterLogCode (e+144) bootstrapCount 12).length=12 := by rfl
  simp only [List.length_map,step9,Nat.add_assoc] at t10
  obtain ⟨root,t11⟩:=t10.parts
  have step10 : bootstrapRootOps.length=25 := by rfl
  simp only [List.length_map,step10,Nat.add_assoc] at t11
  exact ⟨lemma92PatternPassBootstrapSites_at_ops s,lemma92PatternPassBootstrapSites_at_ops st,lemma92PatternPassBootstrapSites_at_boot_params params,lemma92PatternPassBootstrapSites_at_ops arg,lemma92PatternPassBootstrapSites_at_boot_log sum,lemma92PatternPassBootstrapSites_at_ops area,
    lemma92PatternPassBootstrapSites_at_boot_log len,lemma92PatternPassBootstrapSites_at_boot_log exp,lemma92PatternPassBootstrapSites_at_ops slot,lemma92PatternPassBootstrapSites_at_boot_log count,lemma92PatternPassBootstrapSites_at_ops root,lemma92PatternPassBootstrapSites_at_ops t11⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.ReportClockRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem reporter_clock_fits (m n cw : ℕ) (hlen : m ≤ n) (width : 4 ≤ cw) :
    4*m < 2^(cw*ell n) := by
  refine (Nat.mul_le_mul_left 4 hlen).trans_lt ((OutputClock.width_cap n).trans_le ?_)
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ width)

end ExactPatternStream.MachineProof
end

/- Stage.AlternateCompleteProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
attribute [local irreducible] publicPatternLoop

theorem public_trained_length (branch : ℕ) (sweep text : Program) (rawExit : Option ℕ) :
    (publicTrainedLoop branch sweep text rawExit).length=noChangeAddress sweep text := by
  let Q:=publicTrainedLoop branch sweep text rawExit
  let setup:=3312+sweep.length+2858+4
  obtain ⟨_,jmp,_,tail⟩:=public_trained_bootstrap_sites branch sweep text rawExit
  change Q[setup+199]?=some _ at jmp
  change ∀ i,Q[(setup+200)+i]?=text[i]? at tail
  have drop : Q.drop (setup+200)=text:=List.ext_getElem? (fun i=> by rw [List.getElem?_drop];exact tail i)
  have le : setup+199< Q.length:=of_getElem?_eq_some (c:=Q) (i:=setup+199) jmp
  have size:=congrArg List.length drop
  rw [List.length_drop] at size
  change Q.length=(setup+200)+text.length
  omega

theorem completed_program_layout (sweep text : Program) :
    let nc:=noChangeAddress sweep text
    let raw:=rawFinalAddress sweep text
    let footer:=rawFinalFooter sweep text
    let base:=publicTrainedLoop nc sweep text (some raw)
    let pre:=homogeneousReporterPrefix sweep text
    let Q:=completePatternProgram sweep text
    let extension:=text++noChangeReporterOps.map Assignment.instr++rootTextCode pre.length++footer
    Q=publicTrainedLoop nc sweep extension (some raw) ∧
      (∃ tail,Q=seededCountingProgram 174 192 195 288 nc tail) ∧
      (∀ i< noChangeReporterOps.length,Q[nc+i]?=noChangeReporterOps[i]?.map Assignment.instr) ∧
      pre.length=nc+noChangeReporterOps.length ∧ Q[pre.length]?=some (.read 28) ∧
      (∀ i<199,Q[raw+i]?=(patternBootstrapCode raw)[i]?) ∧ Q[raw+199]?=some (.jmp ((3312+sweep.length)+2858+4+200)) := by
  intro nc raw footer base pre Q extension
  have append (a b : Program) : publicTrainedLoop nc sweep (a++b) (some raw)=publicTrainedLoop nc sweep a (some raw)++b := by
    simp only [publicTrainedLoop,publicPatternLoop,patternPromotionProgram,sampledTrainingProgram,sampledPromotionProgram,
      promotePackedProgram,List.append_assoc]
  have linked : Q=publicTrainedLoop nc sweep extension (some raw):=by
    change ((base++_)++_)++_=publicTrainedLoop nc sweep (((text++_)++_)++_) (some raw)
    rw [append,append,append]
  let setup:=3312+sweep.length+2858+4
  obtain ⟨tail,expand⟩:=(public_pattern_loop_layout nc sweep (patternBootstrapCode setup) extension (some raw)).1
  change publicTrainedLoop nc sweep extension (some raw)=firstPublicAdvanceProgram nc setup raw _ at expand
  have counted : ∃ more,Q=seededCountingProgram 174 192 195 288 nc more:=by
    rw [linked,expand]
    simp only [firstPublicAdvanceProgram,firstPublicParentProgram,firstPublicDigestProgram,firstPublicReadbackProgram,
      firstPublicRecordProgram,firstAdaptiveProgram,firstAdaptiveRowPrefix,firstAdaptiveLockPrefix,seededCountingProgram,
      List.append_assoc]
    exact ⟨_,rfl⟩
  have blen : base.length=nc:=public_trained_length nc sweep text (some raw)
  have plen : pre.length=nc+noChangeReporterOps.length:=by
    change (base++noChangeReporterOps.map Assignment.instr).length=_
    rw [List.length_append,blen,List.length_map]
  let front:=pre++rootTextCode pre.length
  have ends : front.length=raw:=by
    change (pre++rootTextCode pre.length).length=rawFinalAddress sweep text
    rw [List.length_append,plen];rfl
  have full : Q=front++(patternBootstrapCode raw)++[.jmp (setup+200)]:=(List.append_assoc ..).symm
  refine ⟨linked,counted,?_,plen,?_,?_,?_⟩
  · intro i hi
    have h:=inline_append base (noChangeReporterOps.map Assignment.instr) (rootTextCode pre.length++footer) i
      (by simpa only [List.length_map] using hi)
    have split : Q=base++(noChangeReporterOps.map Assignment.instr++(rootTextCode pre.length++footer)):=by
      change ((base++_)++_)++_=_
      simp only [List.append_assoc]
      rfl
    rw [split,←blen]
    simpa only [List.append_assoc,List.getElem?_map] using h
  · change ((pre++rootTextCode pre.length)++footer)[pre.length]?=some (.read 28)
    rw [List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  · intro i hi
    rw [full,←ends]
    exact inline_append front (patternBootstrapCode front.length) _ i ((pattern_bootstrap_length _).symm ▸ hi)
  · change Q[raw+199]?=some (.jmp (setup+200))
    rw [full,List.getElem?_append_right (by rw [List.length_append,ends,pattern_bootstrap_length]),List.length_append,
      ends,pattern_bootstrap_length,Nat.sub_self]
    rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.TextLaneStackControl -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks PackedRAM CounterProof ImplementationProof

theorem reset_stack_layout (pre post : Program) :
    ResetStackAt (pre++resetTextStackCode pre.length++post) pre.length := by
  let e:=pre.length
  let Q:=pre++resetTextStackCode e++post
  let test:=textResetTest.map Assignment.instr
  let br : Program := [.bltz 56 (e+192)]
  let body:=resetAtHeaderCode (e+3)
  let advance:=textResetNext.map Assignment.instr
  let last:=advance++[Instr.jmp e]
  have packed (k : ℕ) (hk : k<192) :
      Q[e+k]?=(test++(br++(body++last)))[k]? := inline_append pre _ post k hk
  have lt : test.length=2:=rfl
  have lb : br.length=1:=rfl
  have lrow : body.length=180:=rfl
  have la : advance.length=8:=rfl
  have rest (k : ℕ) (hk : k<190) : Q[e+2+k]?=(br++(body++last))[k]? := by
    rw [Nat.add_assoc,packed _ (by omega),List.getElem?_append_right (by rw [lt];omega),lt,Nat.add_sub_cancel_left]
  have fromRow (k : ℕ) (hk : k<189) : Q[e+3+k]?=(body++last)[k]? := by
    rw [show e+3+k=e+2+(1+k) by omega,rest _ (by omega),List.getElem?_append_right (by rw [lb];omega),lb,Nat.add_sub_cancel_left]
  have exit (k : ℕ) (hk : k<9) : Q[e+183+k]?=last[k]? := by
    rw [show e+183+k=e+3+(180+k) by omega,fromRow _ (by omega),
      List.getElem?_append_right (by rw [lrow];omega),lrow,Nat.add_sub_cancel_left]
  constructor
  · intro k hk;rw [packed _ (by omega),List.getElem?_append_left (lt.symm ▸ hk)];exact List.getElem?_map
  · exact rest 0 (by decide)
  · intro k hk;rw [fromRow k (by omega),List.getElem?_append_left (lrow.symm ▸ hk)]
  · intro k hk;rw [exit k (by omega)];dsimp only [last]
    rw [List.getElem?_append_left (la.symm ▸ hk)];exact List.getElem?_map
  · exact exit 8 (by decide)

end ExactPatternStream.MachineProof
end

/- Stage.TextPhaseLayout -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM SeedRow

private theorem lemma92TextPhaseLayout_InCode.parts {Q xs ys : Program} {e : ℕ} (h : lemma92TextPhaseLayout_InCode Q e (xs++ys)) :
    lemma92TextPhaseLayout_InCode Q e xs ∧ lemma92TextPhaseLayout_InCode Q (e+xs.length) ys := by
  refine ⟨fun k hk=>?_,fun k hk=>?_⟩
  · rw [h k (by simp;omega),List.getElem?_append_left hk]
  · rw [Nat.add_assoc,h _ (by simp;omega),List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
private theorem lemma92TextPhaseLayout_InCode.ops {Q : Program} {ops : List Assignment} {e : ℕ} (h : lemma92TextPhaseLayout_InCode Q e (ops.map Assignment.instr)) :
    ∀ k< ops.length,Q[e+k]?=ops[k]?.map Assignment.instr := by
  intro k hk;rw [h k (by simpa using hk),List.getElem?_map]

theorem text_phase_at_of_inline {Q : Program} {e read : ℕ} (h : ∀ k<(textPhaseCode e read).length,
    Q[e+k]?=(textPhaseCode e read)[k]?) : TextPhaseAt Q e read := by
  have code : lemma92TextPhaseLayout_InCode Q e (textPhaseCode e read):=h
  obtain ⟨prep,tail⟩:=code.parts
  change lemma92TextPhaseLayout_InCode Q (e+96) _ at tail
  obtain ⟨loop,tail₂⟩:=tail.parts
  rw [show (resetTextStackCode (e+96)).length=192 from rfl,show e+96+192=e+288 by omega] at tail₂
  obtain ⟨restore,tail₃⟩:=tail₂.parts
  simp only [List.length_map,copyBank_length,show e+288+33=e+321 by omega] at tail₃
  obtain ⟨terminal,jump⟩:=tail₃.parts
  obtain ⟨save,rest⟩:=prep.parts
  simp only [List.length_map,copyBank_length] at rest
  obtain ⟨root,t₂⟩:=rest.parts
  change lemma92TextPhaseLayout_InCode Q (e+33+13) _ at t₂
  rw [show e+33+13=e+46 by omega] at t₂
  obtain ⟨count,t₃⟩:=t₂.parts
  change lemma92TextPhaseLayout_InCode Q (e+46+17) _ at t₃
  rw [show e+46+17=e+63 by omega] at t₃
  obtain ⟨constants,reset⟩:=t₃.parts
  change lemma92TextPhaseLayout_InCode Q (e+63+23) _ at reset
  rw [show e+63+23=e+86 by omega] at reset
  refine ⟨save.ops,?_,count.ops,constants.ops,reset.ops,?_,restore.ops,terminal.ops,?_⟩
  · constructor
    · intro k hk
      change k<3 at hk
      rw [root k (by change k<13;omega)];interval_cases k <;> rfl
    · intro k hk
      rw [Nat.add_assoc,root _ (by change 3+k<13;omega)];interval_cases k <;> rfl
    · exact root 12 (by change 12<13;decide)
  · have l:=reset_stack_layout (List.replicate (e+96) (.jmp 0)) []
    simp only [List.length_replicate,List.append_nil] at l
    let p:=List.replicate (e+96) (Instr.jmp 0)
    have atLoop (k : ℕ) (hk : k<192) : Q[(e+96)+k]?=(p++resetTextStackCode (e+96))[(e+96)+k]? := by
      rw [loop k hk,List.getElem?_append_right (by simp [p])];simp [p]
    exact ⟨fun k hk=>(atLoop k (by omega)).trans (l.test k hk),atLoop 2 (by decide) |>.trans l.branch,
      fun k hk=> by rw [Nat.add_assoc,atLoop (3+k) (by omega),←Nat.add_assoc];exact l.row k hk,
      fun k hk=> by rw [Nat.add_assoc,atLoop (183+k) (by omega),←Nat.add_assoc];exact l.advance k hk,
      (atLoop 191 (by decide)).trans l.back⟩
  · simpa only [List.length_map,Nat.add_zero,List.getElem?_cons_zero] using jump 0 (by simp)

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternateCountedProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

theorem counted_pattern_program_layout (sweep : Program) (row : ℕ→Program) :
    let text:=learnedTerminalProgram sweep row
    let nc:=noChangeAddress sweep text
    let raw:=rawFinalAddress sweep text
    let phase:=learnedPhaseAddress sweep
    let read:=learnedReadAddress sweep
    let Q:=countedPatternProgram sweep row
    TextPhaseAt Q phase read ∧ Q[read]?=some (.read 28) ∧
      PatternBootstrapAt Q raw ∧ Q[raw+199]?=some (.jmp phase) ∧
      ∃ pre post,pre.length=read ∧ Q=countedTextProgram pre post row := by
  intro text nc raw phase read Q
  let rawExit:=some raw
  let start:=publicTrainedLoop nc sweep [] rawExit
  let stage:=textPhaseCode phase read
  let pre:=start++stage
  let hom:=homogeneousReporterPrefix sweep text
  let trailer:=noChangeReporterOps.map Assignment.instr++(rootTextCode hom.length++rawFinalFooter sweep text)
  let entry:=read+textLeafInputCode.length
  let body:=countedTextBody entry row
  let finish:=entry+body.length
  have first : start.length=phase:=by
    have h:=public_trained_length nc sweep [] rawExit
    simpa only [start,noChangeAddress,phase,learnedPhaseAddress,List.length_nil,Nat.add_zero] using h
  have size : stage.length=321+trainedTerminalOps.length+1:=by
    change 96+(192+(33+(trainedTerminalOps.map Assignment.instr++[Instr.jmp read]).length))=_
    simp;omega
  have atRead : pre.length=read:=by rw [show pre=start++stage from rfl,List.length_append,first,size];rfl
  have flat : publicTrainedLoop nc sweep text rawExit=start++text:=by
    simp only [publicTrainedLoop,publicPatternLoop,patternPromotionProgram,sampledTrainingProgram,sampledPromotionProgram,
      promotePackedProgram,start,List.append_assoc,List.append_nil]
  have link : Q=start++(text++trailer):=by
    change ((publicTrainedLoop nc sweep text rawExit++_)++_)++_=_
    rw [flat]
    simp only [trailer,List.append_assoc]
    rfl
  have sites:=completed_program_layout sweep text
  have rawSites:=sites.2.2.2.2.2
  have textInline (i : ℕ) (hi : i< stage.length) : Q[phase+i]?=stage[i]? := by
    rw [link,←first,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,
      List.getElem?_append_left (by
        change i<(stage++_).length
        rw [List.length_append];omega)]
    change (stage++_)[i]?=stage[i]?
    rw [List.getElem?_append_left hi]
  have get : Q[read]?=some (.read 28):=by
    change Q[phase+(321+trainedTerminalOps.length+1)]?=_
    rw [←size,link,←first,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
    change ((stage++(_++_))++trailer)[stage.length]?=_
    rw [List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have concrete : Q=countedTextProgram pre trailer row:=by
    rw [link]
    simp only [countedTextProgram,List.length_append,atRead]
    simp only [pre,stage,text,learnedTerminalProgram,phase,read,entry,body,finish,List.append_assoc]
  exact ⟨text_phase_at_of_inline textInline,get,pattern_bootstrap_at_of_inline rawSites.1,rawSites.2,pre,trailer,atRead,concrete⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassScanProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport

theorem forward_code_size (e : ℕ) (row : ℕ→Program) :
    e+(textForwardCode e row).length=textForwardStop e row:=by
  simp only [textForwardCode,List.length_append,List.length_map]
  change e+(5+77+(row (e+82)).length+8+1)=_
  unfold textForwardStop
  omega

theorem pattern_sweep_callback (e : ℕ) (row : ℕ→Program) :
    e+(patternSweepProgram e row).length=patternScanReceiver e row+21:=by
  simp only [patternSweepProgram,List.length_append,List.length_map]
  have size : ∀ a b,(patternReceiverCode a b).length=21:=fun _ _=> rfl
  simp only [size,patternScanEntry,patternScanReceiver]
  rw [←forward_code_size]
  omega

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternatePatternInvariant -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

theorem word_from_nat {w n : ℕ} {u : BitVec w} (h : u.toNat=n) : u=BitVec.ofNat w n := by
  rw [←h,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem PatternReadRegisters.frame {σ w p : ℕ} {P : List (Fin σ)} {a : ZMod p} {top : TopRegisters p}
    {c z : Config w} (h : PatternReadRegisters P a top c) (f : ∀ r,r≤32 → z.mem r=c.mem r) :
    PatternReadRegisters P a top z := by
  refine ⟨⟨training_probe_frame _ _ (fun r hr=> f r (by simp only [Finset.mem_insert,Finset.mem_singleton] at hr;omega)) h.sink.probe,
    (congrArg BitVec.toNat (f 4 (by decide))).trans h.sink.digestLength,
    (congrArg BitVec.toNat (f 5 (by decide))).trans h.sink.digestValue,(f 10 (by decide)).trans h.sink.locked⟩,
    (f 13 (by decide)).trans h.width,(f 15 (by decide)).trans h.fuel,(f 8 (by decide)).trans h.unit,
    (congrArg BitVec.toNat (f 16 (by decide))).trans h.residual,(congrArg BitVec.toNat (f 17 (by decide))).trans h.modulus,
    (congrArg BitVec.toNat (f 32 (by decide))).trans h.deadline⟩

theorem PatternPrefixCore.frame {σ w p : ℕ} [NeZero p] {P T : List (Fin σ)} {s : Seeds σ P.length}
    {a : ZMod p} {ω : Tape w} {meaning : TextRowMeaning LaneMemory} {j : ℕ} {c z : Config w}
    (h : PatternPrefixCore P T s a ω meaning j c)
    (f : ∀ r,r≠172 → r≠173 → z.mem r=c.mem r) (coins : z.coinPos=c.coinPos)
    (low : z.written⊆insert 173 (insert 172 c.written)) : PatternPrefixCore P T s a ω meaning j z := by
  obtain ⟨fs,rows,top,payload,initial,st,pos,regs,data,cur,rel,area⟩:=h
  have fixed : Finset.range 512⊆trainedParentArena w σ P.length T.length (seededBuild P T s) top.index:=
    Finset.subset_union_left.trans Finset.subset_union_left
  refine ⟨fs,rows,top,payload,initial,st,pos,regs.frame (fun r hr=> f r (by omega) (by omega)),
    data.frame (fun r hr=> f r (by omega) (by omega)),coins.symm ▸ cur,rel,low.trans ?_⟩
  exact Finset.insert_subset (fixed (by decide)) (Finset.insert_subset (fixed (by decide)) area)

theorem first_read_core {σ w pr : ℕ} [NeZero pr] (P T : List (Fin σ)) (hm : 1≤ P.length)
    (mn : P.length≤ T.length) (twice : T.length≤2*P.length) (Q : Program) (K : ℕ)
    (ω : Tape w) (s : Seeds σ P.length × ZMod pr) (meaning : TextRowMeaning LaneMemory)
    (boot : PublicFirstPatternRead P T hm Q K ω s) (fresh : PatternBornRow (w:=w) P T s.1 meaning 0) :
    let j:=P.findIdx (fun a=> decide (a≠P[0]'hm))
    P≠List.replicate P.length (P[0]'hm) → j+1< P.length →
    ∃ z,streamState Q P T ω (j+1)=some z ∧ z.pc=3310 ∧ z.input=[] ∧ z.output=[] ∧
      (z.mem 172).toNat=P.length-(j+1) ∧ PatternPrefixCore P T s.1 s.2 ω meaning (j+1) z := by
  intro j nonconstant more
  let B:=seededBuild P T s.1
  let L:=lvl B 0
  let D:=lvl B 1
  let top : TopRegisters pr:=⟨P.length+1,1,D.w,.symbol (patternHead D),(0,0)⟩
  let lane:=((canonicalRowInstaller s.1 T.length) (hierarchyRow L)).1
  obtain ⟨c,z,t,row,initial,_,runZ,ready,pc,inp,out,topR,_,_,timer,data,cur,immutable,foot⟩:=boot nonconstant more
  have st : publicPatternState P T s.1 s.2 (j+1)=.reading [lane] [hierarchyRow L] top:=
    public_first_change_state P T s.1 s.2 hm mn twice nonconstant
  have sz:=data.lengths 0 (by decide)
  simp only [Function.update_self] at sz
  have one:=fresh row sz immutable
  have regs : PatternReadRegisters P s.2 top z:=by
    refine ⟨⟨topR.probe,?_,?_,topR.lock⟩,word_from_nat topR.width,word_from_nat topR.fuel,topR.unit,topR.base,topR.modulus,topR.deadline⟩
    · rw [topR.digestLength];rfl
    · rw [topR.digestValue];change 0=(0:ZMod pr).val;simp
  refine ⟨z,ready,pc,inp,out,timer,[lane],[hierarchyRow L],top,Function.update (fun _=>[]) 0 row,initial,st,(by change 0<1;decide),regs,data,cur,?_,runZ ▸ (foot t le_rfl).1⟩
  intro i f atRow
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero,Option.some.injEq] at atRow
    subst f
    exact ⟨rfl,by simpa only [Function.update_self] using one⟩
  | succ i => simp at atRow

end ExactPatternStream.ImplementationProof
end

/- Stage.PublicTrainingEnd -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof

theorem public_training_end {σ p : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length) (a : ZMod p)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (fs : PatternBank LaneMemory) (rows : List LearnedRow) (top : TopRegisters p) :
    let B:=seededBuild P T s
    let L:=lvl B (topIndex B)
    let init : TrainingState LaneMemory p:=.reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩
    let tick:=trainingTick (canonicalRowInstaller s T.length) a
    ((P.take P.length).map Fin.val).foldl tick init=.reading fs rows top →
      top.index=topIndex B ∧ (top.probe,top.digest)=(discoverDigest a (.symbol (patternHead L)) (0,0) (patternTail L)).1 := by
  intro B L init tick current
  obtain ⟨fs',rs,t,before,_,index,_,_,_⟩:=public_training_live P T s a P.length
  change ((P.take P.length).map Fin.val).foldl tick init=.reading fs' rs t at before
  rw [current] at before
  cases before
  rw [List.take_length] at current
  have count:=raw_training_row_count P T s a hm mn twice
  have term:=raw_training_terminal_probe P T s a hm mn twice
  dsimp only at count term
  change (afterTraining ((P.map Fin.val).foldl tick init)).rows.length=topIndex B at count
  change ((afterTraining ((P.map Fin.val).foldl tick init)).probe,(afterTraining ((P.map Fin.val).foldl tick init)).digest)=_ at term
  rw [current] at count term
  exact ⟨index.trans count,term⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternatePatternInduction -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

set_option maxRecDepth 7000
set_option maxHeartbeats 2200000
attribute [local irreducible] publicPatternLoop DynBrooks.run

theorem pattern_all_changes (k : ℕ) : ∃ W : ℕ,∀ cw,W≤ cw → ∀ {σ : ℕ}
    (P T : List (Fin σ)) (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (hn : 3≤ T.length) (alpha : σ≤ T.length^k) (s : Seeds σ P.length)
    (a : ZMod (residualPrime T.length P.length σ : ℕ)) (row textRow : ℕ→Program)
    (meaning : ℕ→TextRowMeaning LaneMemory) (K₀ K₁ : ℕ),
    let m:=P.length
    let n:=T.length
    let w:=cw*ell n
    let p : ℕ:=residualPrime n m σ
    letI : NeZero p:=⟨(residualPrime n m σ).property.ne_zero⟩
    let sweep:=patternSweepProgram 3312 row
    let Q:=countedPatternProgram sweep textRow
    let read:=learnedReadAddress sweep
    let change:=P.findIdx (fun x=> decide (x≠P[0]'hm))
    ∀ (ω : Tape w),P≠List.replicate m (P[0]'hm) →
    PatternBornRow (w:=w) P T s (meaning (change+1)) 0 →
    PublicFirstPatternRead P T hm Q K₀ ω (s,a) → PublicFinalChange P T hm Q read K₁ ω (s,a) →
    (∀ j,change+1≤ j → j< m → ∀ c : Config w,c.pc=3310 → PatternPrefixCore P T s a ω (meaning j) j c →
      PatternWordResult P T s a ω Q row (meaning (j+1)) j c) →
    (∀ j,change+1≤ j → j< m → CountedLivePrefix P T s a ω Q meaning j) ∧
      CountedLearnedExit P T s a ω Q read (meaning m) := by
  obtain ⟨A,finish⟩:=pattern_last_dispatch k
  refine ⟨max A 4,?_⟩
  intro cw wide σ P T hm mn twice hn alpha s a row textRow meaning K₀ K₁ m n w p sweep Q read change
    ω nonconstant born first rawLast one
  letI : NeZero p:=⟨(residualPrime n m σ).property.ne_zero⟩
  let B:=seededBuild P T s
  let text:=learnedTerminalProgram sweep textRow
  let nc:=noChangeAddress sweep text
  let raw:=rawFinalAddress sweep text
  let pre:=homogeneousReporterPrefix sweep text
  let ext:=text++noChangeReporterOps.map Assignment.instr++rootTextCode pre.length++rawFinalFooter sweep text
  let cb:=3312+sweep.length
  let setup:=cb+2858+4
  let phase:=learnedPhaseAddress sweep
  have linked : Q=publicPatternLoop nc sweep (patternBootstrapCode setup) ext (some raw):=
    (completed_program_layout sweep text).1
  have addr : cb=patternScanReceiver 3312 row+21:=pattern_sweep_callback 3312 row
  have sites:=public_pattern_loop_layout nc sweep (patternBootstrapCode setup) ext (some raw)
  rw [←linked] at sites
  have code:=sites.2.2.2.2.2.2.1
  change ∀ i<4,Q[cb+2858+i]?=(patternPhaseCode 3310 (setup+(patternBootstrapCode setup).length+1))[i]? at code
  rw [pattern_bootstrap_length,show setup+199+1=phase from rfl] at code
  obtain ⟨reset,textRead,_⟩:=counted_pattern_program_layout sweep textRow
  obtain ⟨_,endPhase⟩:=finish cw ((le_max_left ..).trans wide)
  have fit : 2*m<2^w:=(by
    have bound:=reporter_clock_fits m n 4 mn (by decide)
    have small:=Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_right (ell n) ((le_max_right ..).trans wide))
    exact (show 2*m≤4*m by omega).trans_lt (bound.trans_le small))
  have wordPos : 0< w:=by by_contra! h;rw [show w=0 by omega] at fit;dsimp [m] at *;omega
  have changeLt : change< m:=(canonical_first_change P hm nonconstant).1
  have atPrefix : ∀ j,change+1≤ j → j< m → CountedLivePrefix P T s a ω Q meaning j := by
    intro j low
    induction j,low using Nat.le_induction with
    | base =>
      intro h
      exact first_read_core P T hm mn twice Q K₀ ω (s,a) (meaning (change+1)) first born nonconstant h
    | succ j low ih =>
      intro h
      have hj : j< m:=by omega
      obtain ⟨c,prior,pc,_,out,left,core⟩:=ih hj
      obtain ⟨b,reach,atB,empty,bo,bt,newCore⟩:=one j low hj c pc core
      have unit : (b.mem 8).toNat=1:=by
        obtain ⟨_,_,_,_,_,_,_,r,_⟩:=newCore
        exact (congrArg BitVec.toNat r.unit).trans (BitVec.toNat_one wordPos)
      have entry : PatternEpochEntry b (cb+2858) (m-j):=⟨addr.symm ▸ atB,empty,bo.trans out,unit,(congrArg BitVec.toNat bt).trans left⟩
      have next:=public_pattern_loop_next P T ω nc sweep (patternBootstrapCode setup) ext h fit c b (some raw)
      rw [←linked] at next
      obtain ⟨z,ready,loc,inp,silent,coin,clock,mem,foot⟩:=next prior reach entry
      exact ⟨z,ready,loc,inp,silent,clock,newCore.frame mem coin foot.le⟩
  refine ⟨atPrefix,?_⟩
  by_cases last : change+1=m
  · obtain ⟨z,rowData,ready,loc,ins,out,height,reporter,immutable,_,area,_⟩:=rawLast nonconstant last
    have terminal:=public_first_change_state P T s a hm mn twice nonconstant
    change publicPatternState P T s a (change+1)=_ at terminal
    rw [last] at terminal born
    let payload:=Function.update (fun _=>[]) 0 rowData
    have sz:=reporter.sizes 0 (by rw [height];decide)
    simp only [Function.update_self] at sz
    have new:=born rowData sz immutable
    refine ⟨z,payload,_,_,_,ready,loc,ins,out,area,reporter,terminal,?_⟩
    intro i lane atLane
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at atLane
      subst lane
      exact ⟨rfl,by simpa only [payload,Function.update_self] using new⟩
    | succ i => simp at atLane
  · let j:=m-1
    have lastWord : j+1=m:=by dsimp [j,m] at *;omega
    have earlier : change+1≤ j:=by omega
    have before : j< m:=by omega
    obtain ⟨c,prior,pc,_,out,left,core⟩:=atPrefix j earlier before
    obtain ⟨b,reach,atB,empty,bo,bt,newCore⟩:=one j earlier before c pc core
    rw [lastWord] at newCore
    obtain ⟨fs,rows,top,payload,initial,current,pos,regs,data,cur,fields,area⟩:=newCore
    obtain ⟨height,finalSink⟩:=public_training_end P T s a hm mn twice fs rows top current
    have finalData : PatternLastData P T s a b payload initial:=by
      refine ⟨height ▸ pos,height ▸ data,?_,regs.residual,regs.modulus,regs.unit,regs.deadline⟩
      dsimp only
      have probe:=regs.sink.probe
      rw [height] at probe
      exact ⟨(congrArg Prod.fst finalSink) ▸ probe,
        regs.sink.digestLength.trans (congrArg (fun q : Probe×(ℕ×ZMod p)=> q.2.1) finalSink),
        regs.sink.digestValue.trans (congrArg (fun q : Probe×(ℕ×ZMod p)=> q.2.2.val) finalSink)⟩
    rw [height] at area
    have timer : (b.mem 172).toNat=1:=by rw [bt,left];omega
    obtain ⟨z,ready,loc,inp,silent,_,terminal,finalArea,_⟩:=endPhase P T s a hm mn twice hn alpha code reset textRead ω j lastWord c b payload initial
      prior reach (addr.symm ▸ atB) empty (bo.trans out) timer area finalData
    exact ⟨z,payload,fs,rows,top,ready,loc,inp,silent,finalArea,terminal,current,fields⟩

end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

theorem solution (k : ℕ) : ∃ W : ℕ,∀ cw,W≤ cw → ∀ {σ : ℕ}
    (P T : List (Fin σ)) (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (hn : 3≤ T.length) (alpha : σ≤ T.length^k) (s : Seeds σ P.length)
    (a : ZMod (residualPrime T.length P.length σ : ℕ)) (row textRow : ℕ→Program)
    (meaning : ℕ→TextRowMeaning LaneMemory) (K₀ K₁ : ℕ),
    let m:=P.length
    let n:=T.length
    let w:=cw*ell n
    let p : ℕ:=residualPrime n m σ
    letI : NeZero p:=⟨(residualPrime n m σ).property.ne_zero⟩
    let sweep:=patternSweepProgram 3312 row
    let Q:=countedPatternProgram sweep textRow
    let read:=learnedReadAddress sweep
    let change:=P.findIdx (fun x=> decide (x≠P[0]'hm))
    ∀ (ω : Tape w),P≠List.replicate m (P[0]'hm) →
    PatternBornRow (w:=w) P T s (meaning (change+1)) 0 →
    PublicFirstPatternRead P T hm Q K₀ ω (s,a) → PublicFinalChange P T hm Q read K₁ ω (s,a) →
    (∀ j,change+1≤ j → j< m → ∀ c : Config w,c.pc=3310 → PatternPrefixCore P T s a ω (meaning j) j c →
      PatternWordResult P T s a ω Q row (meaning (j+1)) j c) →
    (∀ j,change+1≤ j → j< m → CountedLivePrefix P T s a ω Q meaning j) ∧
      CountedLearnedExit P T s a ω Q read (meaning m) :=
  @ExactPatternStream.ImplementationProof.pattern_all_changes k
