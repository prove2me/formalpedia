-- Prove2me | solution 1 for EulerianLE.lemma_36
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-12T09:17:03.870379+00:00
-- url     : https://prove2.me/submissions/b767a181-72cc-4541-b785-74dc467a5b57

import Definitions.hex_35.hex_5e.Def_EulerianLE_Code
import Definitions.hex_01.hex_35.Def_EulerianLE_LReach
import Definitions.hex_70.hex_c5.Def_EulerianLE_Run
import Definitions.hex_a6.hex_1b.Def_EulerianLE_chunkCode
import Definitions.hex_db.hex_dd.Def_EulerianLE_relayTrail
import Mathlib

namespace EulerianLE
namespace LocalHistory

variable {G : Network} {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)}
variable {tag : Tag P} {c z : Config G P}

/-- Status, queue lengths and physical counters use the global configuration.
Only the high-water mark of observed positions needs an additional witness. -/
def view (c : Config G P) (v : G.V) (obs : Fin (G.deg v) → Nat) : LConfig (P v) :=
  ⟨c.status v, c.lens v, fun i => c.sent ⟨v,i⟩, fun i => c.consumed ⟨v,i⟩, obs⟩

private theorem lensFun (c : Config G P) (v : G.V) :
    c.lens v = fun i => (c.queue ⟨v,i⟩).length := rfl

private theorem viewEnabled (c : Config G P) (v : G.V) (obs) :
    (view c v obs).enabled = c.enabled v := by
  cases hs : c.status v with
  | asleep | completed => simp [Config.enabled, LConfig.enabled, view, hs]
  | running s => cases hi : (P v).step s <;> simp [Config.enabled, LConfig.enabled, view, hs, hi]

private theorem updateAt {α : Type} (f : G.Port → α) (v : G.V) (i : Fin (G.deg v)) (x : α) :
    (fun j => Function.update f ⟨v,i⟩ x ⟨v,j⟩) = Function.update (fun j => f ⟨v,j⟩) i x := by
  funext j
  by_cases h : j = i <;> simp [h]

private theorem lensAt (f : G.Port → List Phase) (v : G.V) (i : Fin (G.deg v)) (q : List Phase) :
    (fun j => (Function.update f ⟨v,i⟩ q ⟨v,j⟩).length) =
      Function.update (fun j => (f ⟨v,j⟩).length) i q.length := by
  funext j
  by_cases h : j = i <;> simp [h]

private theorem port_ne {u : G.V} {p : G.Port} (h : u ≠ p.1) (i : Fin (G.deg u)) :
    (⟨u,i⟩ : G.Port) ≠ p := fun eq => h (congrArg Sigma.fst eq)

def site : Event G → G.V
  | .wake v | .op v => v
  | .deliver p => p.1

theorem away (e : Event G) (h : c.step tag e = some z) (v : G.V)
    (hne : v ≠ site e) (obs) : view z v obs = view c v obs := by
  have neq (p : G.Port) (hp : v ≠ p.1) (i : Fin (G.deg v)) := port_ne hp i
  cases e <;> simp only [site] at hne <;> simp only [Config.step] at h <;> repeat' split at h
  all_goals first | contradiction | (cases h; simp +contextual [view, lensFun, hne, neq])

end LocalHistory
end EulerianLE

namespace EulerianLE
namespace SchedulerGate

variable {G : Network} {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)}
variable {tag : Tag P} {c z : Config G P}

private def site : Event G → G.V
  | .wake v | .op v => v
  | .deliver p => p.1

theorem opPossible (v : G.V) :
    (c.step tag (.op v)).isSome = c.enabled v := by
  cases hs : c.status v with
  | asleep | completed => simp [Config.step, Config.enabled, hs]
  | running s =>
    cases hi : (P v).step s with
    | send | tau | complete => simp [Config.step, Config.enabled, hs, hi]
    | test gs fl sc =>
      cases hf : fireFrom (c.lens v) gs 0 with
      | none => cases fl <;> simp [Config.step, Config.enabled, hs, hi, hf]
      | some triple =>
        obtain ⟨n,g,i⟩ := triple
        cases ht : g.take <;> simp [Config.step, Config.enabled, hs, hi, hf, ht]

private theorem enabled_congr (u : G.V) (hs : z.status u = c.status u)
    (hq : ∀ i, z.queue ⟨u,i⟩ = c.queue ⟨u,i⟩) : z.enabled u = c.enabled u := by
  have hl : z.lens u = c.lens u := funext fun i => congrArg List.length (hq i)
  simp only [Config.enabled, hs, hl]

private theorem port_ne {u : G.V} {p : G.Port} (h : u ≠ p.1) (i : Fin (G.deg u)) :
    (⟨u,i⟩ : G.Port) ≠ p := fun eq => h (congrArg Sigma.fst eq)

/-- Sending changes remote transit, not the receiving node's enabledness. Only
wake and delivery may break quiet, and each can enable at most its own site. -/
private theorem unchanged (e : Event G) (h : c.step tag e = some z) (u : G.V)
    (hn : u ≠ site e) : z.enabled u = c.enabled u := by
  cases e <;> simp only [site] at hn <;> simp only [Config.step] at h <;> repeat' split at h
  all_goals first | contradiction | (
    cases h
    apply enabled_congr
    · first | rfl | exact Function.update_of_ne hn _ _
    · intro i
      first | rfl | exact Function.update_of_ne (port_ne hn i) _ _)

private theorem wake_quiet (v : G.V) (h : c.step tag (.wake v) = some z) : c.Quiet := by
  by_contra nq
  cases hs : c.status v <;> simp [Config.step, hs, nq] at h

private theorem deliver_quiet (p : G.Port) (h : c.step tag (.deliver p) = some z) : c.Quiet := by
  by_contra nq
  cases ht : c.transit p <;> simp [Config.step, ht, nq] at h

private def Exclusive (c : Config G P) := ∀ u v, c.enabled u = true → c.enabled v = true → u = v

private theorem active_before (e : Event G) (step : c.step tag e = some z) (one : Exclusive c)
    (u : G.V) (hu : c.enabled u = true) : e = .op u := by
  cases e with
  | wake v => simp [wake_quiet v step u] at hu
  | deliver p => simp [deliver_quiet p step u] at hu
  | op v =>
    have hv : c.enabled v = true := by rw [← opPossible (tag := tag), step]; rfl
    rw [one v u hv hu]

private theorem exclusive_step (e : Event G) (h : c.step tag e = some z) (one : Exclusive c) :
    Exclusive z := by
  have onlySite (u : G.V) (hu : z.enabled u = true) : u = site e := by
    by_contra ne
    rw [unchanged e h u ne] at hu
    have eq := active_before e h one u hu
    exact ne (by rw [eq]; rfl)
  exact fun u v hu hv => (onlySite u hu).trans (onlySite v hv).symm

/-- At every time of every mission run, fair or not, at most one node can act. -/
theorem uniqueEnabled (ρ : Run P tag) (t : Nat) :
    ∀ u v, (ρ.cfg t).enabled u = true → (ρ.cfg t).enabled v = true → u = v := by
  change Exclusive (ρ.cfg t)
  induction t with
  | zero => rw [ρ.start]; simp [Exclusive, Config.init, Config.enabled]
  | succ t ih =>
    have h := ρ.next t
    cases he : ρ.ev t with
    | none => rw [he] at h; rw [h.1]; exact ih
    | some e => rw [he] at h; exact exclusive_step e h ih

/-- In particular, an A operation that is enabled in the composed run cannot be
starved by B activity. This follows from legality, without instruction fairness. -/
theorem nextOp (ρ : Run P tag) (t : Nat) (v : G.V) (hv : (ρ.cfg t).enabled v = true) :
    ρ.ev t = some (.op v) := by
  have h := ρ.next t
  cases he : ρ.ev t with
  | none =>
    rw [he] at h
    rw [← opPossible (tag := tag), h.2 (.op v)] at hv
    contradiction
  | some e =>
    rw [he] at h
    rw [active_before e h (uniqueEnabled ρ t) v hv]

end SchedulerGate
end EulerianLE

namespace EulerianLE.PairProjection
open LocalHistory

variable {G : Network} {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)}
variable {tag : Tag P} {c z : Config G P}

theorem operation (v : G.V) (h : c.step tag (.op v) = some z) (obs) :
    ∃ a, (view c v obs).opStep = some (view z v a) := by
  cases hs : c.status v with
  | asleep | completed => simp [Config.step, hs] at h
  | running s =>
    cases hi : (P v).step s with
    | send | tau | complete =>
      simp [Config.step, hs, hi] at h; subst z
      refine ⟨obs, ?_⟩
      simp [LConfig.opStep, view, hs, hi, lensFun, updateAt]
    | test gs fl sc =>
      cases hf : fireFrom (c.lens v) gs 0 with
      | none =>
        cases fl <;> simp [Config.step, hs, hi, hf] at h; subst z
        refine ⟨obs, ?_⟩
        simp [LConfig.opStep, view, hs, hi, hf, lensFun] at *
      | some triple =>
        obtain ⟨n,g,i⟩ := triple
        cases ht : g.take <;> simp [Config.step, hs, hi, hf, ht] at h <;> subst z
        all_goals
          refine ⟨Function.update obs i (max (obs i) (c.consumed ⟨v,i⟩ + max g.need 1)), ?_⟩
          simp [LConfig.opStep, view, hs, hi, hf, ht, lensFun, lensAt, updateAt] at *

theorem transition (v : G.V) (e : Event G) (h : c.step tag e = some z) (obs) :
    ∃ a, view z v a = view c v obs ∨ LStep (P v) (view c v obs) (view z v a) := by
  by_cases hv : v = site e
  · subst v
    cases e with
    | op v =>
      obtain ⟨a,op⟩ := operation v h obs
      exact ⟨a,Or.inr (.op _ _ op)⟩
    | wake v =>
      simp only [Config.step] at h; repeat' split at h
      all_goals first | contradiction | (cases h; exact ⟨obs, Or.inr (by simpa [view, site, lensFun] using (LStep.wake (view c v obs) (by change c.status v = .asleep; assumption)))⟩)
    | deliver p =>
      obtain ⟨v,i⟩ := p
      cases ht : c.transit ⟨v,i⟩ with
      | nil => simp [Config.step, ht] at h
      | cons a tl =>
        by_cases hq : c.Quiet
        · simp [Config.step, ht, hq] at h; subst z
          have hdis : (view c v obs).enabled = false := (viewEnabled c v obs).trans (hq v)
          exact ⟨obs, Or.inr (by simpa [view, site, lensFun, lensAt] using (LStep.deliver (view c v obs) i hdis))⟩
        · simp [Config.step, ht, hq] at h
  · exact ⟨obs, Or.inl (away e h v hv obs)⟩

end EulerianLE.PairProjection

namespace EulerianLE.ChunkParallel

variable {d : ℕ} {S O : Type}
private abbrev Branches (d : ℕ) (S : Type) := List (List (Frame d S))

private theorem indexed {α : Type} (xs : List α) (base n : ℕ) (a : α) (h : (n,a) ∈ withIdx xs base) :
    ∃ j, n = base+j ∧ xs[j]? = some a := by
  induction xs generalizing base with
  | nil => simp [withIdx] at h
  | cons x xs ih =>
    simp only [withIdx,List.mem_cons,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|h
    · exact ⟨0,by simp,rfl⟩
    · obtain ⟨j,hn,hj⟩ := ih (base+1) h; exact ⟨j+1,by omega,hj⟩

private theorem activeMem (xs : List (ℕ × BStep d S)) {n b} (h : firstActive xs = some (n,b)) :
    (n,b) ∈ xs ∧ b ≠ .finished ∧ ∀ g k, b ≠ .block g k := by
  induction xs with
  | nil => simp [firstActive] at h
  | cons x xs ih =>
    obtain ⟨j,x⟩ := x
    cases x <;> simp [firstActive] at h
    all_goals first | (obtain ⟨rfl,rfl⟩ := h; simp) | (obtain ⟨hm,ok⟩ := ih h; exact ⟨List.mem_cons_of_mem _ hm,ok⟩)

private theorem blockedMem (xs : List (ℕ × BStep d S)) {n g f} (h : (n,g,f) ∈ blockedOf xs) :
    (n,BStep.block g f) ∈ xs := by
  induction xs with
  | nil => simp [blockedOf] at h
  | cons x xs ih =>
    obtain ⟨j,x⟩ := x
    cases x <;> simp only [blockedOf,List.mem_cons,Prod.mk.injEq] at h
    all_goals first | (rcases h with ⟨rfl,rfl,rfl⟩|h; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (ih h)) | exact List.mem_cons_of_mem _ (ih h)

private theorem fired {α : Type} (f : α → Guard d) (xs : List α) (q : Fin d → ℕ) (base n : ℕ)
    {g p} (h : fireFrom q (xs.map f) base = some (n,g,p)) :
    ∃ j a, xs[j]? = some a ∧ n = base+j ∧ f a = g ∧ p ∈ g.ports := by
  induction xs generalizing base with
  | nil => simp [fireFrom] at h
  | cons x xs ih =>
    cases hs : (f x).select q with
    | some u =>
      simp [fireFrom,hs] at h; obtain ⟨rfl,rfl,rfl⟩ := h
      refine ⟨0,x,rfl,by simp,rfl,?_⟩
      have ok := List.find?_some hs; simp at ok; exact ok.1
    | none =>
      obtain ⟨j,a,hj,hn,hg,hp⟩ := ih (base+1) (by simpa [fireFrom,hs] using h)
      exact ⟨j+1,a,hj,by omega,hg,hp⟩

/-- The selected index is an index into the original list of branches, even
when finished/blocked branches earlier in the list have been skipped. -/
def Pick (ctx : Ctx d S) (bs : List (List (Frame d S))) (j : ℕ) (b : BStep d S) : Prop :=
  ∃ st, bs[j]? = some st ∧ bstep ctx st = b

private theorem pickMem (ctx : Ctx d S) (bs : Branches d S) {j b}
    (hm : (j,b) ∈ withIdx (bs.map (bstep ctx)) 0) : Pick ctx bs j b := by
  obtain ⟨n,hn,hs⟩ := indexed _ _ _ _ hm; simp at hn; subst j
  rw [List.getElem?_map] at hs; cases h : bs[n]? with
  | none => simp [h] at hs
  | some st => exact ⟨st,h,by simpa [h] using hs⟩

/-- A specification of a single parallel interpreter instruction. For tests,
we record both the syntactic guards (important for port termination) and the
actual successor for every queue profile on which a guard fires. -/
inductive Dispatch (ctx : Ctx d S) (main : List (Frame d S)) (bs : List (List (Frame d S)))
    (out : Ctx d S → O) : Instr d (RunState d S) O → Prop where
  | join (h : ∀ st ∈ bs, st = []) : Dispatch ctx main bs out (.tau ⟨ctx,main,none⟩)
  | halt (j) (h : Pick ctx bs j .halt) : Dispatch ctx main bs out (.complete (out ctx))
  | tau (j c s) (h : Pick ctx bs j (.tau c s)) : Dispatch ctx main bs out (.tau ⟨c,main,some (bs.set j s)⟩)
  | send (j i c s) (h : Pick ctx bs j (.send i c s)) : Dispatch ctx main bs out (.send i ⟨c,main,some (bs.set j s)⟩)
  | test (gs sc) (guards : ∀ g ∈ gs, ∃ j f, Pick ctx bs j (.block g f))
      (success : ∀ q n g p, fireFrom q gs 0 = some (n,g,p) → p ∈ g.ports ∧
        ∃ j f, Pick ctx bs j (.block g f) ∧ sc n p = ⟨(f p).1,main,some (bs.set j (f p).2)⟩) :
      Dispatch ctx main bs out (.test gs none sc)

theorem dispatch (ctx : Ctx d S) (main : List (Frame d S)) (bs : List (List (Frame d S))) (out : Ctx d S → O) :
    Dispatch ctx main bs out (RunState.step out ⟨ctx,main,some bs⟩) := by
  let xs := withIdx (bs.map (bstep ctx)) 0
  cases ha : firstActive xs with
  | some pair =>
    obtain ⟨j,b⟩ := pair; obtain ⟨hm,hfin,hblock⟩ := activeMem xs ha; have h := pickMem ctx bs hm
    change firstActive (withIdx (bs.map (bstep ctx)) 0) = some (j,b) at ha
    cases b with
    | finished => contradiction
    | block g f => exact (hblock g f rfl).elim
    | halt => simpa [RunState.step,ha] using Dispatch.halt (main := main) (out := out) j h
    | tau c s => simpa [RunState.step,ha] using Dispatch.tau (main := main) (out := out) j c s h
    | send i c s => simpa [RunState.step,ha] using Dispatch.send (main := main) (out := out) j i c s h
  | none =>
    change firstActive (withIdx (bs.map (bstep ctx)) 0) = none at ha
    simp only [RunState.step,ha]
    split
    · rename_i h; apply Dispatch.join; simpa using h
    · apply Dispatch.test
      · intro g h; obtain ⟨⟨j,g',f⟩,hm,rfl⟩ := List.mem_map.mp h
        exact ⟨j,f,pickMem ctx bs (blockedMem xs hm)⟩
      · intro q n g p hf
        obtain ⟨u,⟨j,g',f⟩,hu,hn,hg,hp⟩ := fired _ _ _ _ _ hf
        simp only [Nat.zero_add] at hn; subst u; subst g
        exact ⟨hp,j,f,pickMem ctx bs (blockedMem xs (List.mem_of_getElem? hu)),by simp [hu]⟩

private theorem indexMem {α : Type} {xs : List α} {n a} (h : xs[n]? = some a) (base : ℕ) :
    (base+n,a) ∈ withIdx xs base := by
  induction xs generalizing base n with
  | nil => simp at h
  | cons x xs ih =>
    cases n with
    | zero => simp at h; subst a; simp [withIdx]
    | succ n => exact List.mem_cons_of_mem _ (by rw [show base + (n+1) = base+1+n by omega]; exact ih h (base+1))

private theorem allWaiting (xs : List (ℕ × BStep d S)) (ha : firstActive xs = none)
    {j b} (hm : (j,b) ∈ xs) : b = .finished ∨ ∃ g f, b = .block g f ∧ (j,g,f) ∈ blockedOf xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨u,hd⟩ := x
    cases hd <;> simp [firstActive] at ha
    all_goals rcases List.mem_cons.mp hm with he|hh
    all_goals first | (cases he; simp [blockedOf]) | (rcases ih ha hh with h|⟨g,f,h,hmem⟩; exact Or.inl h; exact Or.inr ⟨g,f,h,by simp [blockedOf,hmem]⟩)

/-- A blocked parallel test lists *every* waiting branch, not just the branch
that wins if a guard fires. This converse is needed for progress. -/
theorem testCovers {ctx : Ctx d S} {main : List (Frame d S)} {bs : List (List (Frame d S))} {out : Ctx d S → O}
    {gs fl sc} (ins : RunState.step out ⟨ctx,main,some bs⟩ = .test gs fl sc)
    {j b} (pick : Pick ctx bs j b) (active : b ≠ .finished) : ∃ g f, b = .block g f ∧ g ∈ gs := by
  obtain ⟨st,hst,hb⟩ := pick
  have hm := indexMem (List.getElem?_map (f := bstep ctx) (l := bs) (i := j) ▸ (show (bs[j]?).map (bstep ctx) = some b by simp [hst,hb])) 0
  simp only [Nat.zero_add] at hm
  unfold RunState.step at ins
  cases ha : firstActive (withIdx (bs.map (bstep ctx)) 0) with
  | some z => obtain ⟨idx,x⟩ := z; cases x <;> simp [ha] at ins
  | none =>
    simp only [ha] at ins; split at ins
    · contradiction
    · cases ins
      obtain h|⟨g,f,rfl,mem⟩ := allWaiting _ ha hm
      · contradiction
      · exact ⟨g,f,rfl,List.mem_map.mpr ⟨_,mem,rfl⟩⟩

theorem readyGuard {gs : List (Guard d)} (g : Guard d) (hg : g ∈ gs) (q : Fin d → ℕ) (i : Fin d)
    (hmem : i ∈ g.ports) (hneed : max g.need 1 ≤ q i) (k : ℕ) : fireFrom q gs k ≠ none := by
  induction gs generalizing k with
  | nil => contradiction
  | cons a gs ih =>
    cases h : a.select q with
    | some p => simp [fireFrom,h]
    | none =>
      rcases List.mem_cons.mp hg with rfl|hg
      · have := List.find?_eq_none.mp h i (List.mem_finRange i); simp [hmem,hneed] at this
      · simpa [fireFrom,h] using ih hg (k+1)

end EulerianLE.ChunkParallel

namespace EulerianLE.BranchProgress
open ChunkParallel
abbrev Stack (d : ℕ) (S : Type) := List (Frame d S)
variable {d : ℕ} {S : Type}

/-- A bound on branch operations, independent of intervening shared-context
writes. Each wait can be enabled by one pulse at one of its ports. -/
def Bounded : ℕ → Stack d S → Prop
  | 0, st => ∀ ctx, bstep ctx st = .finished
  | n+1, st => ∀ ctx, match bstep ctx st with
    | .finished => True
    | .halt => False
    | .send _ _ s | .tau _ s => Bounded n s
    | .block g f => g.need ≤ 1 ∧ g.ports.Nonempty ∧ ∀ p ∈ g.ports, Bounded n (f p).2

private theorem extend {st : Stack d S} {n} (h : Bounded n st) : Bounded (n+1) st := by
  induction n generalizing st with
  | zero => intro ctx; rw [h ctx]; trivial
  | succ n ih =>
    intro ctx; specialize h ctx; cases he : bstep ctx st <;> rw [he] at h
    all_goals first | trivial | contradiction | exact ih h | exact ⟨h.1,h.2.1,fun p hp => ih (h.2.2 p hp)⟩
private theorem mono {st : Stack d S} {n m} (h : Bounded n st) (le : n ≤ m) : Bounded m st := by
  induction m,le using Nat.le_induction with | base => exact h | succ _ _ ih => exact extend ih

def depth : ORLine d → ℕ
  | .ret _ => 1
  | .i8 | .i13 | .f2s _ _ | .p12s => 2
  | .i7 | .i12 | .f2 _ | .p12 => 3
  | .i6 | .i11 | .f1s _ _ | .p11s => 4
  | .i4 | .f1 _ | .p11 => 5
  | .i3 | .p3 _ => 6

theorem orBound (i j : Fin d) (k : OrOut → Code d S) (rest : Stack d S) (n : ℕ)
    (endB : ∀ o, Bounded n (.code (k o)::rest)) (l : ORLine d) :
    Bounded (n + depth l) (.orf ⟨i,j,l⟩ k :: rest) := by
  have down (m : ORLine d) (h : depth m < depth l) := orBound i j k rest n endB m
  cases l with
  | ret o => intro ctx; exact endB o
  | i3 | i7 | i12 | f1s | f2s | p11s | p12s => intro ctx; dsimp [bstep,orStep,BStep.sendAt]; apply mono (down _ ?_) <;> simp [depth]
  | i4 | i6 | i8 | i11 | i13 | p3 | f1 | f2 | p11 | p12 =>
    intro ctx; dsimp [bstep,orStep,BStep.takeAt]; refine ⟨by decide,by simp,?_⟩
    intro q hq; try split_ifs
    all_goals apply mono (down _ ?_) <;> simp [depth]
termination_by depth l

private theorem call (a : Fin d × Fin d) (i j : Fin d) (bit : Bool) :
    Bounded 9 [.code (.orCall (.participant bit) i j fun o => .set (setOut a o) .done)] := by
  intro ctx
  apply orBound i j _ _ 2 _ (.p3 bit)
  intro o ctx ctx' ctx''; rfl

private theorem forward (i j : Fin d) {k : Code d S} {n} (h : Bounded n [.code k]) :
    Bounded (n+2) [.code (.consumeAt {i,j} fun s => .send (if s = i then j else i) k)] := by
  intro ctx; refine ⟨le_rfl,by simp,?_⟩; intro q _ ctx'; exact h

theorem relayBound (a : Fin d × Fin d) : Bounded 17 [.code (relayBranch a)] := by
  obtain ⟨i,j⟩ := a; unfold relayBranch; apply forward; apply forward
  intro ctx; dsimp [bstep]; split
  · apply mono (n := 10) _ (by decide); intro ctx'; exact call _ _ _ _
  · intro ctx' w; refine ⟨le_rfl,by simp,?_⟩; intro q _ ctx''; exact call _ _ _ _

inductive Capacity : List (Stack d S) → ℕ → Prop where
  | nil : Capacity [] 0
  | cons {s ss n m} : Bounded n s → Capacity ss m → Capacity (s::ss) (n+m)

theorem initial (as : Pairs d) : Capacity ((as.map relayBranch).map fun c => [.code c]) (17*as.length) := by
  induction as with | nil => exact .nil | cons a as ih => simpa [Nat.mul_add,Nat.add_comm] using Capacity.cons (relayBound a) ih

private theorem changeOne {bs : List (Stack d S)} {N j s s'} (cap : Capacity bs N) (hs : bs[j]? = some s)
    (change : ∀ n, Bounded n s → ∃ m < n, Bounded m s') : ∃ N' < N, Capacity (bs.set j s') N' := by
  induction cap generalizing j with
  | nil => simp at hs
  | @cons st tail n m head cap ih =>
    cases j with
    | zero => simp at hs; subst s; obtain ⟨n',lt,bd⟩ := change _ head; exact ⟨n'+m,by omega,.cons bd cap⟩
    | succ j => obtain ⟨m',lt,cap'⟩ := ih hs; exact ⟨n+m',by omega,.cons head cap'⟩

private theorem boundedAt {bs : List (Stack d S)} {N j : ℕ} {s} (cap : Capacity bs N) (hs : bs[j]? = some s) : ∃ n, Bounded n s := by
  induction cap generalizing j with
  | nil => simp at hs
  | cons head _ ih => cases j with
    | zero => simp at hs; subst s; exact ⟨_,head⟩
    | succ j => exact ih hs

theorem tauLess {ctx : Ctx d S} {bs N j c s} (cap : Capacity bs N) (hp : Pick ctx bs j (.tau c s)) :
    ∃ M < N, Capacity (bs.set j s) M := by
  obtain ⟨st,sel,h⟩ := hp; apply changeOne cap sel; intro n bd
  cases n with
  | zero => have eq := bd ctx; rw [h] at eq; contradiction
  | succ n => refine ⟨n,Nat.lt_succ_self _,?_⟩; have v := bd ctx; rwa [h] at v

theorem sendLess {ctx : Ctx d S} {bs N j i c s} (cap : Capacity bs N) (hp : Pick ctx bs j (.send i c s)) :
    ∃ M < N, Capacity (bs.set j s) M := by
  obtain ⟨st,sel,h⟩ := hp; apply changeOne cap sel; intro n bd
  cases n with
  | zero => have eq := bd ctx; rw [h] at eq; contradiction
  | succ n => refine ⟨n,Nat.lt_succ_self _,?_⟩; have v := bd ctx; rwa [h] at v

theorem testLess {ctx : Ctx d S} {bs N j g f p} (cap : Capacity bs N) (hp : Pick ctx bs j (.block g f)) (mem : p ∈ g.ports) :
    ∃ M < N, Capacity (bs.set j (f p).2) M := by
  obtain ⟨st,sel,h⟩ := hp; apply changeOne cap sel; intro n bd
  cases n with
  | zero => have eq := bd ctx; rw [h] at eq; contradiction
  | succ n => refine ⟨n,Nat.lt_succ_self _,?_⟩; have v := bd ctx; rw [h] at v; exact v.2.2 p mem

theorem guardInfo {ctx : Ctx d S} {bs N j g f} (cap : Capacity bs N) (hp : Pick ctx bs j (.block g f)) :
    g.need ≤ 1 ∧ g.ports.Nonempty := by
  obtain ⟨st,sel,h⟩ := hp; obtain ⟨n,bd⟩ := boundedAt cap sel
  cases n with
  | zero => have eq := bd ctx; rw [h] at eq; contradiction
  | succ n => have v := bd ctx; rw [h] at v; exact ⟨v.1,v.2.1⟩

private theorem finishedEmpty (ctx : Ctx d S) (st : Stack d S) (h : bstep ctx st = .finished) : st = [] := by
  cases st with
  | nil => rfl
  | cons fr tl => cases fr with
    | orf o k => cases o with | mk i j line => cases line <;> simp [bstep,orStep,BStep.takeAt,BStep.sendAt] at h
    | code c => cases c <;> simp [bstep,BStep.sendAt] at h <;> split at h <;> contradiction

theorem waiting {O : Type} (ctx : Ctx d S) (main : Stack d S) (bs : List (Stack d S)) (out : Ctx d S → O)
    {gs fl sc} (ins : RunState.step out ⟨ctx,main,some bs⟩ = .test gs fl sc) : ∃ g ∈ gs, ∃ j f, Pick ctx bs j (.block g f) := by
  have notEmpty : ¬ ∀ s ∈ bs, s = [] := by
    intro all; unfold RunState.step at ins
    cases h : firstActive (withIdx (bs.map (bstep ctx)) 0) with
    | none => simp [h] at ins; rw [if_pos all] at ins; contradiction
    | some v => obtain ⟨j,b⟩ := v; cases b <;> simp [h] at ins
  push Not at notEmpty; obtain ⟨s,hs,nonempty⟩ := notEmpty
  obtain ⟨j,hjlt,hj⟩ := List.mem_iff_getElem.mp hs
  have pick : Pick ctx bs j (bstep ctx s) := ⟨s,by simp [List.getElem?_eq_getElem hjlt,hj],rfl⟩
  obtain ⟨g,f,eq,hg⟩ := testCovers ins pick (fun h => nonempty (finishedEmpty ctx s h))
  exact ⟨g,hg,j,f,eq ▸ pick⟩

variable {O : Type} (code : Code d S) (s₀ : S) (out : Ctx d S → O)
private abbrev PC := LConfig (code.prog s₀ out)
variable {code s₀ out}

theorem advance {c z : PC code s₀ out} {ctx main bs N} (cap : Capacity bs N)
    (hs : c.status = .running ⟨ctx,main,some bs⟩) (op : c.opStep = some z) :
    z.status = .running ⟨ctx,main,none⟩ ∨ ∃ M < N, ∃ ctx' bs', z.status = .running ⟨ctx',main,some bs'⟩ ∧ Capacity bs' M := by
  let st : (code.prog s₀ out).State := ⟨ctx,main,some bs⟩
  change c.status = .running st at hs
  have ins : Dispatch ctx main bs out ((code.prog s₀ out).step st) := dispatch ..
  simp only [LConfig.opStep,hs] at op; generalize hi : (code.prog s₀ out).step st = instr at ins op
  cases ins with
  | join => cases Option.some.inj op; exact Or.inl rfl
  | halt _ pick =>
    obtain ⟨s,sel,h⟩ := pick; obtain ⟨n,bd⟩ := boundedAt cap sel
    cases n with | zero => have eq := bd ctx; rw [h] at eq; contradiction | succ n => have eq := bd ctx; rw [h] at eq; exact False.elim eq
  | tau _ _ _ pick => obtain ⟨m,lt,ok⟩ := tauLess cap pick; cases Option.some.inj op; exact Or.inr ⟨m,lt,_,_,rfl,ok⟩
  | send _ _ _ _ pick => obtain ⟨m,lt,ok⟩ := sendLess cap pick; cases Option.some.inj op; exact Or.inr ⟨m,lt,_,_,rfl,ok⟩
  | test gs sc _ success =>
    cases hf : fireFrom c.queue gs 0 with
    | none => simp [hf] at op
    | some v => obtain ⟨n,g,p⟩ := v; obtain ⟨mem,_,_,pick,hsc⟩ := success _ _ _ _ hf
                obtain ⟨m,lt,ok⟩ := testLess cap pick mem
                cases ht : g.take <;> simp [hf,ht,hsc] at op <;> subst z <;> exact Or.inr ⟨m,lt,_,_,rfl,ok⟩

end EulerianLE.BranchProgress

namespace EulerianLE.PairFrame
open BranchProgress
variable {d : ℕ}
abbrev St (d : ℕ) := Stack d (Store d)
abbrev Env (d : ℕ) := Ctx d (Store d)

/-- Even if one input gets a third pulse and the forwarding argument stops
applying, the branch still cannot affect the other pairs' counters. -/
inductive Clean (ports : Finset (Fin d)) : St d → Prop where
  | mk {st}
    (tauEq : ∀ (c z : Env d) s, bstep c st = .tau z s → z.sig = c.sig)
    (tau : ∀ (c z : Env d) s, bstep c st = .tau z s → Clean ports s)
    (sendEq : ∀ (c z : Env d) p s, bstep c st = .send p z s →
      p ∈ ports ∧ z.sig = Function.update c.sig p (c.sig p + 1))
    (send : ∀ (c z : Env d) p s, bstep c st = .send p z s → Clean ports s)
    (testEq : ∀ (c : Env d) g f, bstep c st = .block g f → ∀ p ∈ g.ports,
      p ∈ ports ∧ (f p).1.sig = c.sig)
    (test : ∀ (c : Env d) g f, bstep c st = .block g f → ∀ p ∈ g.ports,
      Clean ports (f p).2) : Clean ports st

private def Good (ports : Finset (Fin d)) (c : Env d) : BStep d (Store d) → Prop
  | .tau z s => z.sig = c.sig ∧ Clean ports s
  | .send p z s => p ∈ ports ∧ z.sig = Function.update c.sig p (c.sig p + 1) ∧ Clean ports s
  | .block g f => ∀ p ∈ g.ports, p ∈ ports ∧ (f p).1.sig = c.sig ∧ Clean ports (f p).2
  | _ => True

private theorem make {ports : Finset (Fin d)} {s : St d} (h : ∀ c, Good ports c (bstep c s)) : Clean ports s := by
  constructor
  · intro c z t e; have a := h c; rw [e] at a; exact a.1
  · intro c z t e; have a := h c; rw [e] at a; exact a.2
  · intro c z p t e; have a := h c; rw [e] at a; exact ⟨a.1,a.2.1⟩
  · intro c z p t e; have a := h c; rw [e] at a; exact a.2.2
  · intro c g f e p hp; have a := h c; rw [e] at a; exact ⟨(a p hp).1,(a p hp).2.1⟩
  · intro c g f e p hp; have a := h c; rw [e] at a; exact (a p hp).2.2

private def Legal (ps : Finset (Fin d)) : ORLine d → Prop
  | .f1 s => s ∈ ps
  | _ => True

private theorem orClean {ps : Finset (Fin d)} (i j : Fin d) (hi : i ∈ ps) (hj : j ∈ ps)
    (k : OrOut → Code d (Store d)) (ret : ∀ o, Clean ps [.code (k o)])
    (l : ORLine d) (leg : Legal ps l) : Clean ps [.orf ⟨i,j,l⟩ k] := by
  have down (m : ORLine d) (lt : depth m < depth l) := orClean i j hi hj k ret m
  apply make; intro c
  cases l with
  | ret o => exact ⟨rfl,ret o⟩
  | i3 | i7 | i12 | f1s | f2s | p11s | p12s =>
    dsimp [bstep,orStep,BStep.sendAt,Good]
    refine ⟨?_,rfl,down _ ?_ ?_⟩
    all_goals first | assumption | (simp [Legal,depth]; done) | (split <;> assumption)
  | i4 | i6 | i8 | i11 | i13 | p3 | f1 | f2 | p11 | p12 =>
    dsimp [bstep,orStep,BStep.takeAt,Good]
    intro p hp
    have mem : p ∈ ps := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      simp only [Legal] at leg
      grind
    refine ⟨mem,rfl,?_⟩
    try split_ifs
    all_goals apply down <;> simp [depth,Legal,mem]
termination_by depth l

private theorem call {ps : Finset (Fin d)} (a : Fin d × Fin d) (i j : Fin d) (hi : i ∈ ps) (hj : j ∈ ps) (b : Bool) :
    Clean ps [.code (.orCall (.participant b) i j (fun o => .set (setOut a o) .done))] := by
  apply make; intro c; refine ⟨rfl,orClean i j hi hj _ ?_ (.p3 b) trivial⟩
  intro o; apply make; intro w; refine ⟨rfl,?_⟩; apply make; intro z; refine ⟨rfl,?_⟩
  apply make; intro u; trivial

private theorem forward (i j : Fin d) {k : Code d (Store d)} (h : Clean {i,j} [.code k]) :
    Clean {i,j} [.code (.consumeAt {i,j} fun p => .send (if p = i then j else i) k)] := by
  apply make; intro c p hp; refine ⟨hp,rfl,?_⟩
  apply make; intro z; refine ⟨?_,rfl,h⟩; split <;> simp

theorem initial (a : Fin d × Fin d) : Clean {a.1,a.2} [.code (relayBranch a)] := by
  obtain ⟨i,j⟩ := a
  unfold relayBranch; apply forward; apply forward
  apply make; intro c; dsimp [bstep,Good]; split
  · refine ⟨rfl,?_⟩; apply make; intro w; exact ⟨rfl,call _ _ _ (by simp) (by simp) _⟩
  · refine ⟨rfl,?_⟩; apply make; intro w; refine ⟨rfl,?_⟩
    apply make; intro z p hp; refine ⟨hp,rfl,?_⟩; apply make; intro u
    refine ⟨rfl,call _ _ _ ?_ ?_ _⟩ <;> split_ifs <;> simp

end EulerianLE.PairFrame

namespace EulerianLE.PairScript
open PairFrame
variable {d : ℕ}

/-- The numbers k,l count completed forwards from i and j. A branch can
also have an input reserved by a peek, or one forward awaiting its send. -/
inductive Mode (d : ℕ) where
  | clear
  | held (p : Fin d)
  | owed (p : Fin d)
  deriving DecidableEq

def Posted (i j : Fin d) (c : Env d) : Prop :=
  c.store.qout i = some (.one false) ∧ c.store.qout j = some (.one false)

abbrev Pred (d : ℕ) := ℕ → ℕ → Mode d → Bool → St d → Prop

def Take (next : Pred d) (i j : Fin d) (k l : ℕ) (p : Fin d) (s : St d) : Prop :=
  (p = i → k < 2 → next k l (.owed i) false s) ∧
  (p = j → l < 2 → next k l (.owed j) false s)

/-- For a capped relay no witness, reflected result or zero can be written.
The output and pairing inherited from the initial chunk survive the join. -/
def Preserves (a z : Store d) : Prop :=
  z.pi = a.pi ∧ z.result = a.result ∧ z.term = a.term ∧ ∀ p, z.qout p = a.qout p ∨ z.qout p = some (.one false)

theorem Preserves.same (a : Store d) : Preserves a a := ⟨rfl,rfl,rfl,fun _ => Or.inl rfl⟩

def Rule (c : Env d) (next : Pred d) (i j : Fin d) (k l : ℕ) (m : Mode d) (paid : Bool) : BStep d (Store d) → Prop
  | .finished => m = .clear ∧ paid = true ∧ k = 2 ∧ l = 2
  | .halt => False
  | .tau z s => m = .clear ∧ Preserves c.store z.store ∧ ∃ b, (b = true → paid = true ∨ Posted i j z) ∧ next k l .clear b s
  | .send p _ s =>
      (m = .owed i ∧ p = j ∧ next (k+1) l .clear false s) ∨
      (m = .owed j ∧ p = i ∧ next k (l+1) .clear false s)
  | .block g f =>
      g.need = 1 ∧
      ((m = .clear ∧ g.ports = {i,j} ∧ k+l < 4) ∨
        (∃ p, m = .held p ∧ g.ports = {p} ∧ g.take = true)) ∧
      ∀ p ∈ g.ports, if g.take then Take next i j k l p (f p).2
        else next k l .clear false (f p).2 ∨ next k l (.held p) false (f p).2

def Script (i j : Fin d) : ℕ → Pred d
  | 0 => fun k l m paid s => s = [] ∧ m = .clear ∧ paid = true ∧ k = 2 ∧ l = 2
  | n+1 => fun k l m paid s => ∀ c : Env d, c.sig i = l → c.sig j = k →
      Rule c (Script i j n) i j k l m paid (bstep c s)

variable {i j : Fin d} {k l n : ℕ} {s : St d} {m : Mode d} {paid : Bool}

theorem swap (h : Script i j n k l m paid s) : Script j i n l k m paid s := by
  induction n generalizing k l m paid s with
  | zero => obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    intro c hj hi
    specialize h c hi hj
    cases he : bstep c s <;> rw [he] at h
    · exact ⟨h.1,h.2.1,h.2.2.2,h.2.2.1⟩
    · exact h
    · obtain ⟨eq,keep,b,cert,tail⟩ := h
      refine ⟨eq,keep,b,fun hb => ?_,ih tail⟩
      exact (cert hb).imp_right And.symm
    · rcases h with ⟨a,b,r⟩ | ⟨a,b,r⟩
      · exact Or.inr ⟨a,b,ih r⟩
      · exact Or.inl ⟨a,b,ih r⟩
    · rename_i g f
      obtain ⟨need,shape,step⟩ := h
      refine ⟨need,?_,?_⟩
      · simpa only [Finset.pair_comm j i,Nat.add_comm l k] using shape
      · intro p hp; specialize step p hp
        cases ht : g.take <;> simp only [ht,Bool.false_eq_true,↓reduceIte] at step ⊢
        · exact step.imp (fun a => ih a) (fun a => ih a)
        · exact ⟨fun e b => ih (step.2 e b),fun e b => ih (step.1 e b)⟩

theorem sendI {t : St d} (eq : ∀ c, ∃ z, bstep c s = .send j z t)
    (go : Script i j n (k+1) l .clear false t) : Script i j (n+1) k l (.owed i) false s := by
  intro c _ _; obtain ⟨z,hz⟩ := eq c; rw [hz]; exact Or.inl ⟨rfl,rfl,go⟩

theorem sendJ {t : St d} (eq : ∀ c, ∃ z, bstep c s = .send i z t)
    (go : Script i j n k (l+1) .clear false t) : Script i j (n+1) k l (.owed j) false s := by
  intro c _ _; obtain ⟨z,hz⟩ := eq c; rw [hz]; exact Or.inr ⟨rfl,rfl,go⟩

theorem both (small : k+l < 4) {f : Fin d → St d}
    (eq : ∀ c, ∃ g : Fin d → Env d × St d, bstep c s = .block ⟨1,{i,j},true⟩ g ∧ ∀ p, (g p).2 = f p)
    (left : k < 2 → Script i j n k l (.owed i) false (f i))
    (right : l < 2 → Script i j n k l (.owed j) false (f j)) : Script i j (n+1) k l .clear false s := by
  intro c _ _; obtain ⟨g,e,r⟩ := eq c; rw [e]
  refine ⟨rfl,Or.inl ⟨rfl,rfl,small⟩,?_⟩
  intro p _; rw [r]; exact ⟨fun e => by subst p; exact left,fun e => by subst p; exact right⟩

end EulerianLE.PairScript

namespace EulerianLE.PairScript
open PairFrame
variable {d : ℕ} {i j : Fin d} {a : Fin d × Fin d} {n : ℕ}

def Finish (a : Fin d × Fin d) (o : OrOut) : Code d (Store d) := .set (setOut a o) .done
def AtOR (a : Fin d × Fin d) (i j : Fin d) (l : ORLine d) : St d := [.orf ⟨i,j,l⟩ (Finish a)]
def Call (a : Fin d × Fin d) (i j : Fin d) (b : Bool) : Code d (Store d) :=
  .orCall (.participant b) i j (Finish a)

private theorem empty (i j : Fin d) (n : ℕ) : Script i j n 2 2 .clear true [] := by
  cases n with
  | zero => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | succ n => intro _ _ _; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem reported (ends : a = (i,j) ∨ a = (j,i)) :
    Script i j (n+3) 2 2 .clear false (AtOR a i j (.ret (.one false))) := by
  intro c _ _; refine ⟨rfl,⟨rfl,rfl,rfl,fun _ => Or.inl rfl⟩,false,by simp,?_⟩
  intro w _ _; refine ⟨rfl,⟨rfl,rfl,rfl,?_⟩,true,?_,?_⟩
  · intro p; by_cases hp : p = a.1 <;> by_cases hq : p = a.2 <;> simp [setOut,Function.update,hp,hq]
  · intro _; right; rcases ends with rfl | rfl <;> simp [Posted,setOut,Function.update]
  · intro z _ _; exact ⟨rfl,Preserves.same _,true,fun _ => Or.inl rfl,empty i j n⟩

/-- After three forwards only the deficient input can still be taken.
The split case has clockwise count 0 or 1 after the remaining pulse;
the double case has count 0. -/
private theorem last (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i)) {k l w : ℕ}
    (pattern : (k=1 ∧ l=2 ∧ w=0) ∨ (k=2 ∧ l=1 ∧ w≤1)) :
    Script i j (n+5) k l .clear false (AtOR a i j (.f2 w)) := by
  refine both (f := fun p => AtOR a i j (.f2s p (w + if p = i then 1 else 0))) (by omega)
    (fun c => ⟨_,rfl,fun _ => rfl⟩) ?_ ?_
  · intro h; obtain ⟨rfl,rfl,rfl⟩ := (show k=1 ∧ l=2 ∧ w=0 by omega)
    intro c _ _
    simp only [AtOR,bstep,orStep,BStep.sendAt,if_true,Rule]
    exact Or.inl ⟨trivial,trivial,reported ends⟩
  · intro h; obtain ⟨rfl,rfl,hw⟩ := (show k=2 ∧ l=1 ∧ w≤1 by omega)
    intro c _ _
    have nw : w ≠ 2 := by omega
    simp only [AtOR,bstep,orStep,BStep.sendAt,ne.symm,if_false,Nat.add_zero,nw,Rule]
    exact Or.inr ⟨trivial,trivial,reported ends⟩

private theorem waitI (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i)) :
    Script i j (n+7) 1 1 (.held i) false (AtOR a i j (.f1 i)) := by
  intro c _ _; refine ⟨rfl,Or.inr ⟨i,rfl,rfl,rfl⟩,?_⟩
  intro p hp; have eq : p = i := Finset.mem_singleton.mp hp; subst p
  refine ⟨fun _ _ => ?_,fun h => (ne h).elim⟩
  intro z _ _
  simp only [AtOR,bstep,orStep,BStep.takeAt,BStep.sendAt,if_true,Rule]
  exact Or.inl ⟨trivial,trivial,last ne ends (Or.inr ⟨rfl,rfl,by decide⟩)⟩

private theorem waitJ (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i)) {k l : ℕ}
    (pattern : (k=1 ∧ l=1) ∨ (k=2 ∧ l=0)) :
    Script i j (n+7) k l (.held j) false (AtOR a i j (.f1 j)) := by
  intro c _ _; refine ⟨rfl,Or.inr ⟨j,rfl,rfl,rfl⟩,?_⟩
  intro p hp; have eq : p = j := Finset.mem_singleton.mp hp; subst p
  refine ⟨fun h => (ne.symm h).elim,fun _ _ => ?_⟩
  intro z _ _
  simp only [AtOR,bstep,orStep,BStep.takeAt,BStep.sendAt,ne.symm,if_false,Rule]
  exact Or.inr ⟨trivial,trivial,last ne ends (by omega)⟩

/-- A participant with a true bit can reflect only after consuming a third
pulse at its clockwise input. That continuation is outside the cap. -/
theorem participant (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i)) {k l : ℕ} {b : Bool}
    (pattern : (k=1 ∧ l=1 ∧ b=false) ∨ (k=2 ∧ l=0)) :
    Script i j (n+9) k l .clear false [.code (Call a i j b)] := by
  intro c _ _; refine ⟨rfl,⟨rfl,rfl,rfl,fun _ => Or.inl rfl⟩,false,by simp,?_⟩
  intro z _ _; refine ⟨rfl,Or.inl ⟨rfl,rfl,by rcases pattern with h|h <;> omega⟩,?_⟩
  intro p hp; right
  change p ∈ ({i,j} : Finset (Fin d)) at hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  change Script i j (n+7) k l (.held p) false (AtOR a i j (if p = j ∨ b = false then .f1 p else .p11))
  rcases hp with hp | hp <;> subst p
  · rcases pattern with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [if_pos (Or.inr rfl)]; exact waitI ne ends
    · suffices ∀ q, q = ORLine.f1 i ∨ q = .p11 → Script i j (n+7) 2 0 (.held i) false (AtOR a i j q) by
        apply this; split <;> simp
      rintro q (rfl|rfl) <;> intro w _ _ <;> refine ⟨rfl,Or.inr ⟨i,rfl,rfl,rfl⟩,?_⟩
      all_goals
        intro p hp; have eq : p = i := Finset.mem_singleton.mp hp; subst p
        exact ⟨fun _ h => (by omega),fun e => (ne e).elim⟩
  · rw [if_pos (Or.inl rfl)]; exact waitJ ne ends (pattern.imp_left fun h => ⟨h.1,h.2.1⟩)

end EulerianLE.PairScript

namespace EulerianLE.PairScript
open PairFrame
variable {d : ℕ} {i j : Fin d} {a : Fin d × Fin d}

private def BitCall (a : Fin d × Fin d) (i j p : Fin d) : Code d (Store d) := .get fun c =>
  Call a i j (decide (p = i) && c.store.pi.any fun b => decide (c.store.qcls b.1 ≠ .nonCounting))

private theorem double (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i)) :
    Script i j 12 2 0 .clear false [.code (.set (setQcls a .nonCounting)
      (.waitAt 1 {i,j} (BitCall a i j)))] := by
  intro c _ _; refine ⟨rfl,⟨rfl,rfl,rfl,fun _ => Or.inl rfl⟩,false,by simp,?_⟩
  intro z _ _; refine ⟨rfl,Or.inl ⟨rfl,rfl,by decide⟩,?_⟩
  intro p _; left; intro w _ _
  exact ⟨rfl,⟨rfl,rfl,rfl,fun _ => Or.inl rfl⟩,false,by simp,participant (n := 0) ne ends (Or.inr ⟨rfl,rfl⟩)⟩

private def classify (i j : Fin d) : Code d (Store d) := .get fun c =>
  if c.sig i = 1 ∧ c.sig j = 1 then .set (setQcls (i,j) .counting) (Call (i,j) j i false)
  else
    let cw := if c.sig i = 2 then i else j
    .set (setQcls (i,j) .nonCounting) <| .waitAt 1 {i,j} (BitCall (i,j) (if cw=i then j else i) cw)

private theorem classified (ne : i ≠ j) {k l : ℕ} (sum : k+l=2) :
    Script i j 13 k l .clear false [.code (classify i j)] := by
  intro c hi hj; refine ⟨rfl,⟨rfl,rfl,rfl,fun _ => Or.inl rfl⟩,false,by simp,?_⟩
  rcases (show (k=1 ∧ l=1) ∨ (k=2 ∧ l=0) ∨ (k=0 ∧ l=2) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp only [hi,hj,and_self,if_true]
    intro z _ _; refine ⟨rfl,⟨rfl,rfl,rfl,fun _ => Or.inl rfl⟩,false,by simp,?_⟩
    exact swap (participant (n := 2) ne.symm (Or.inr rfl) (Or.inl ⟨rfl,rfl,rfl⟩))
  · simpa [hi,hj,ne.symm] using (double ne (Or.inl rfl))
  · simpa [hi,hj,Finset.pair_comm j i] using (swap (double ne.symm (Or.inr rfl)))

private def fwd (i j : Fin d) (b : Code d (Store d)) : Code d (Store d) :=
  .consumeAt {i,j} fun p => .send (if p=i then j else i) b

private theorem forward {b : Code d (Store d)} {n t : ℕ} (ne : i ≠ j) (small : t < 4)
    (next : ∀ k l, k+l=t+1 → Script i j n k l .clear false [.code b]) :
    ∀ k l, k+l=t → Script i j (n+2) k l .clear false [.code (fwd i j b)] := by
  intro k l sum
  refine both (f := fun p => [.code (.send (if p=i then j else i) b)]) (by omega)
    (fun c => ⟨_,rfl,fun _ => rfl⟩) ?_ ?_
  · intro _; rw [if_pos rfl]; intro c _ _; exact Or.inl ⟨rfl,rfl,next _ _ (by omega)⟩
  · intro _; rw [if_neg ne.symm]; intro c _ _; exact Or.inr ⟨rfl,rfl,next _ _ (by omega)⟩

theorem start (ne : i ≠ j) : Script i j 17 0 0 .clear false [.code (relayBranch (i,j))] := by
  change Script i j 17 0 0 .clear false [.code (fwd i j (fwd i j (classify i j)))]
  exact forward (t := 0) ne (by decide) (forward (t := 1) ne (by decide) (fun _ _ => classified ne)) 0 0 rfl

end EulerianLE.PairScript

namespace EulerianLE.PairCell
open PairFrame PairScript
variable {d : ℕ} {i j p : Fin d} {seen : Prop} {q r s : Fin d → ℕ} {st st' : St d} {c z : Env d}

def Fit (i j : Fin d) (q r s : Fin d → ℕ) (m : Mode d) : Prop :=
  r i = s j + (if m = .owed i then 1 else 0) ∧
  r j = s i + (if m = .owed j then 1 else 0) ∧
  ∀ p, m = .held p → (p = i ∨ p = j) ∧ 0 < q p

def Tracks (i j : Fin d) (seen : Prop) (q r s : Fin d → ℕ) (st : St d) : Prop :=
  r i ≤ 2 → r j ≤ 2 → ∃ n m b, Script i j n (s j) (s i) m b st ∧ Fit i j q r s m ∧ (b = true → seen)

theorem move {q' r' s' : Fin d → ℕ} (h : Tracks i j seen q r s st)
    (qi : q i ≤ q' i) (qj : q j ≤ q' j) (ri : r' i = r i) (rj : r' j = r j)
    (si : s' i = s i) (sj : s' j = s j) : Tracks i j seen q' r' s' st := by
  intro x y; rw [ri] at x; rw [rj] at y
  obtain ⟨n,m,b,script,⟨l,w,held⟩,posted⟩ := h x y
  refine ⟨n,m,b,by rwa [si,sj],⟨by rwa [ri,sj],by rwa [rj,si],?_⟩,posted⟩
  intro p hp; obtain ⟨mem,pos⟩ := held p hp
  exact ⟨mem,lt_of_lt_of_le pos (by rcases mem with rfl|rfl <;> assumption)⟩

theorem unfoldStep (h : Tracks i j seen q r s st) (sig : c.sig = s) (x : r i ≤ 2) (y : r j ≤ 2) :
    ∃ n m b, Rule c (Script i j n) i j (s j) (s i) m b (bstep c st) ∧ Fit i j q r s m ∧ (b = true → seen) := by
  obtain ⟨n,m,b,script,fit,posted⟩ := h x y
  cases n with
  | zero => obtain ⟨rfl,e,a,l,w⟩ := script; exact ⟨0,m,b,⟨e,a,l,w⟩,fit,posted⟩
  | succ n => exact ⟨n,m,b,script c (congrFun sig _) (congrFun sig _),fit,posted⟩

theorem safe (h : Tracks i j seen q r s st) (x : r i ≤ 2) (y : r j ≤ 2) : s j ≤ r i ∧ s i ≤ r j := by
  obtain ⟨_,_,_,_,⟨a,b,_⟩,_⟩ := h x y; omega

theorem tau (h : Tracks i j seen q r s st) (sig : c.sig = s) (e : bstep c st = .tau z st')
    (record : Posted i j z → seen) : Tracks i j seen q r s st' := by
  intro x y; obtain ⟨n,m,b,rule,fit,post⟩ := unfoldStep h sig x y; rw [e] at rule
  obtain ⟨rfl,_,b',w,t⟩ := rule
  exact ⟨n,_,b',t,fit,fun hb => (w hb).elim post record⟩

theorem send (ne : i ≠ j) (h : Tracks i j seen q r s st) (sig : c.sig = s) (e : bstep c st = .send p z st') :
    Tracks i j seen q r (Function.update s p (s p + 1)) st' := by
  intro x y; obtain ⟨n,m,b,rule,fit,_⟩ := unfoldStep h sig x y; rw [e] at rule
  rcases rule with ⟨rfl,rfl,t⟩ | ⟨rfl,rfl,t⟩
  all_goals
    refine ⟨n,.clear,false,?_,?_,by simp⟩
    · simpa [ne,ne.symm] using t
    · simp [Fit,ne,ne.symm] at fit ⊢; exact fit

theorem test (ne : i ≠ j) (h : Tracks i j seen q r s st) (sig : c.sig = s)
    {g : Guard d} {f} (e : bstep c st = .block g f) (mem : p ∈ g.ports) (inside : p = i ∨ p = j)
    (pos : 0 < q p) : Tracks i j seen (if g.take then Function.update q p (q p-1) else q)
      (if g.take then Function.update r p (r p+1) else r) s (f p).2 := by
  cases take : g.take with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte]; intro x y
    obtain ⟨n,m,b,rule,fit,_⟩ := unfoldStep h sig x y; rw [e] at rule
    obtain ⟨_,shape,w⟩ := rule
    have mc : m = .clear := shape.elim And.left (by rintro ⟨_,_,_,a⟩; simp [take] at a)
    subst m; specialize w p mem; rw [if_neg (by simp [take])] at w
    rcases w with a|a
    · exact ⟨n,_,false,a,fit,by simp⟩
    · refine ⟨n,.held p,false,a,?_,by simp⟩
      simp [Fit] at fit ⊢; exact ⟨fit.1,fit.2,inside,pos⟩
  | true =>
    simp only [↓reduceIte]; intro x y
    have prev (a) : r a ≤ Function.update r p (r p + 1) a := by simp [Function.update]; split <;> simp_all
    obtain ⟨n,m,b,rule,fit,_⟩ := unfoldStep h sig ((prev _).trans x) ((prev _).trans y); rw [e] at rule
    obtain ⟨_,shape,w⟩ := rule
    have counts : r i = s j ∧ r j = s i := by
      rcases shape with ⟨rfl,_⟩ | ⟨u,rfl,_⟩ <;> simpa [Fit] using And.intro fit.1 fit.2.1
    specialize w p mem; rw [if_pos take] at w
    rcases inside with rfl|rfl
    · refine ⟨n,.owed _,false,w.1 rfl ?_,?_,by simp⟩
      · simp at x; omega
      · simp [Fit,ne,ne.symm,counts.1,counts.2]
    · refine ⟨n,.owed _,false,w.2 rfl ?_,?_,by simp⟩
      · simp at y; omega
      · simp [Fit,ne,ne.symm,counts.1,counts.2]

/-- At a scheduler boundary there is no send in progress and no singleton
wait can be blocked. A finished pair must have posted its result. -/
theorem still (h : Tracks i j seen q r s st) (sig : c.sig = s)
    (x : q i + r i ≤ 2) (y : q j + r j ≤ 2)
    (idle : bstep c st = .finished ∨ ∃ g f, bstep c st = .block g f ∧ ∀ p ∈ g.ports, q p < max g.need 1) :
    q i + r i = s j ∧ q j + r j = s i ∧ (s i = 2 → s j = 2 → seen) := by
  obtain ⟨_,m,b,rule,fit,paid⟩ := unfoldStep h sig (by omega) (by omega)
  rcases idle with e | ⟨g,f,e,absent⟩
  · rw [e] at rule; obtain ⟨rfl,b',sj,si⟩ := rule
    simp [Fit] at fit; exact ⟨by omega,by omega,fun _ _ => paid b'⟩
  · rw [e] at rule; obtain ⟨need,shape,_⟩ := rule
    rw [need] at absent
    rcases shape with ⟨rfl,ports,small⟩ | ⟨p,rfl,ports,_⟩
    · have a := absent i (by simp [ports]); have b := absent j (by simp [ports])
      simp [Fit] at fit; refine ⟨by omega,by omega,?_⟩; intros; omega
    · have a := absent p (by simp [ports]); have w := (fit.2.2 p rfl).2; omega

theorem done (h : Tracks i j seen q r s []) (x : r i ≤ 2) (y : r j ≤ 2) :
    s i = 2 ∧ s j = 2 ∧ r i = 2 ∧ r j = 2 ∧ seen := by
  let env : Env d := ⟨Store.fresh (.none,[]),s,fun _ => 0⟩
  obtain ⟨_,m,b,rule,fit,paid⟩ := unfoldStep (c := env) h rfl x y
  change m = .clear ∧ b = true ∧ s j = 2 ∧ s i = 2 at rule
  obtain ⟨rfl,b',sj,si⟩ := rule
  simp [Fit] at fit; exact ⟨si,sj,by omega,by omega,paid b'⟩

end EulerianLE.PairCell

namespace EulerianLE.PairFocus
open PairFrame PairCell ChunkParallel
variable {d : ℕ} {i j : Fin d} {seen : Prop} {q r s : Fin d → ℕ} {bs : List (St d)} {c z : Env d}

/-- Observe one stored pair. Even an uncapped neighboring branch cannot
change either counter, nor consume either of the observed inputs. -/
structure Focus (i j : Fin d) (seen : Prop) (q r s : Fin d → ℕ) (bs : List (St d)) (n : ℕ) : Prop where
  here : ∃ st, bs[n]? = some st ∧ Clean {i,j} st ∧ Tracks i j seen q r s st
  away : ∀ k, k ≠ n → ∀ st, bs[k]? = some st → ∃ ps : Finset (Fin d), i ∉ ps ∧ j ∉ ps ∧ Clean ps st

variable {n a : ℕ} {st t : St d}

private theorem separated {xs : Pairs d} (nd : (xs.flatMap fun b => [b.1,b.2]).Nodup)
    (hi : xs[n]? = some (i,j)) {b : Fin d × Fin d} (hb : xs[a]? = some b) (ne : a ≠ n) :
    i ∉ ({b.1,b.2} : Finset (Fin d)) ∧ j ∉ ({b.1,b.2} : Finset (Fin d)) := by
  induction xs generalizing n a with
  | nil => simp at hi
  | cons x xs ih =>
    change (x.1 :: x.2 :: xs.flatMap fun b => [b.1,b.2]).Nodup at nd
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    cases n <;> cases a
    · contradiction
    · simp at hi; subst x; simp only [List.getElem?_cons_succ] at hb
      have mem : b ∈ xs := List.mem_of_getElem? hb
      simp only [List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at nd
      simp only [Finset.mem_insert,Finset.mem_singleton]
      exact ⟨fun h => nd.1.2 ⟨b,mem,h⟩,fun h => nd.2.1 ⟨b,mem,h⟩⟩
    · simp at hb; subst x; simp only [List.getElem?_cons_succ] at hi
      have mem : (i,j) ∈ xs := List.mem_of_getElem? hi
      simp only [List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at nd
      simp only [Finset.mem_insert,Finset.mem_singleton]
      have l : ¬ (b.1 = i ∨ b.1 = j) := fun h => nd.1.2 ⟨(i,j),mem,h⟩
      have r : ¬ (b.2 = i ∨ b.2 = j) := fun h => nd.2.1 ⟨(i,j),mem,h⟩
      grind
    · exact ih nd.2.2 hi hb (by omega)

theorem initial {xs : Pairs d} (hp : IsPairing xs) (sel : xs[n]? = some (i,j)) (ne : i ≠ j)
    (zero : ∀ p, s p = 0 ∧ r p = 0) :
    Focus i j seen q r s ((xs.map relayBranch).map fun b => [.code b]) n := by
  constructor
  · refine ⟨[.code (relayBranch (i,j))],by simp [sel],PairFrame.initial (i,j),?_⟩
    intro _ _; refine ⟨17,.clear,false,?_,?_,by simp⟩
    · rw [(zero i).1,(zero j).1]; exact PairScript.start ne
    · simp [Fit,(zero i).1,(zero i).2,(zero j).1,(zero j).2]
  · intro k diff u eq
    simp only [List.getElem?_map] at eq
    cases hb : xs[k]? with
    | none => simp [hb] at eq
    | some b =>
      simp [hb] at eq; subst u
      have dis := separated (hp.nodup_iff.mpr (List.nodup_finRange _)) sel hb diff
      exact ⟨_,dis.1,dis.2,PairFrame.initial _⟩

theorem push (h : Focus i j seen q r s bs n) (p : Fin d) :
    Focus i j seen (Function.update q p (q p + 1)) r s bs n := by
  obtain ⟨u,sel,cl,tr⟩ := h.here
  have mono (x : Fin d) : q x ≤ Function.update q p (q p + 1) x := by
    by_cases e : x = p <;> simp [e]
  exact ⟨⟨u,sel,cl,move tr (mono _) (mono _) rfl rfl rfl rfl⟩,h.away⟩

private theorem update {q' r' s' : Fin d → ℕ} (h : Focus i j seen q r s bs n) (sel : bs[a]? = some st)
    (clean : ∀ ps, Clean ps st → Clean ps t ∧ ∀ p ∉ ps, q p ≤ q' p ∧ r' p = r p ∧ s' p = s p)
    (own : Clean {i,j} st → Tracks i j seen q r s st → Tracks i j seen q' r' s' t) :
    Focus i j seen q' r' s' (bs.set a t) n := by
  have atNew : (bs.set a t)[a]? = some t := by simp [List.getElem?_eq_some_iff.mp sel |>.choose]
  constructor
  · obtain ⟨u,eq,cl,tr⟩ := h.here
    by_cases e : a = n
    · subst a; rw [eq] at sel; cases sel; exact ⟨t,atNew,(clean _ cl).1,own cl tr⟩
    · obtain ⟨ps,hi,hj,other⟩ := h.away a e st sel
      have same := (clean ps other).2
      obtain ⟨qi,ri,si⟩ := same i hi; obtain ⟨qj,rj,sj⟩ := same j hj
      exact ⟨u,by simpa [List.getElem?_set,e,Ne.symm e] using eq,cl,move tr qi qj ri rj si sj⟩
  · intro k kn u eu; by_cases e : k = a
    · subst k; rw [atNew] at eu; cases eu
      obtain ⟨ps,hi,hj,other⟩ := h.away a kn st sel
      exact ⟨ps,hi,hj,(clean ps other).1⟩
    · exact h.away k kn u (by simpa [List.getElem?_set,e,Ne.symm e] using eu)

private theorem footprint (h : Focus i j seen q r s bs n) (sel : bs[a]? = some st) : ∃ ps, Clean ps st := by
  by_cases e : a = n
  · subst a; obtain ⟨u,eq,cl,_⟩ := h.here; rw [eq] at sel; cases sel; exact ⟨_,cl⟩
  · obtain ⟨ps,_,_,cl⟩ := h.away a e _ sel; exact ⟨_,cl⟩

theorem tau (h : Focus i j seen q r s bs n) (sig : c.sig = s) (pick : Pick c bs a (.tau z t))
    (record : PairScript.Posted i j z → seen) : z.sig = s ∧ Focus i j seen q r s (bs.set a t) n := by
  obtain ⟨u,sel,e⟩ := pick
  have step (ps) (cl : Clean ps u) : z.sig = c.sig ∧ Clean ps t := by
    cases cl with | mk he ht _ _ _ _ => exact ⟨he _ _ _ e,ht _ _ _ e⟩
  obtain ⟨ps,cl⟩ := footprint h sel
  exact ⟨(step _ cl).1.trans sig,update h sel (fun _ k => ⟨(step _ k).2,fun _ _ => ⟨le_rfl,rfl,rfl⟩⟩)
    (fun _ tr => PairCell.tau tr sig e record)⟩

theorem send (ne : i ≠ j) (h : Focus i j seen q r s bs n) (sig : c.sig = s) {p}
    (pick : Pick c bs a (.send p z t)) : z.sig = Function.update s p (s p + 1) ∧
    Focus i j seen q r (Function.update s p (s p + 1)) (bs.set a t) n := by
  obtain ⟨u,sel,e⟩ := pick
  have step (ps) (cl : Clean ps u) : p ∈ ps ∧ z.sig = Function.update s p (s p + 1) ∧ Clean ps t := by
    cases cl with | mk _ _ he hs _ _ =>
      obtain ⟨used,eq⟩ := he _ _ _ _ e
      exact ⟨used,by rwa [← sig],hs _ _ _ _ e⟩
  obtain ⟨ps,cl⟩ := footprint h sel
  refine ⟨(step _ cl).2.1,update h sel ?_ (fun _ tr => PairCell.send ne tr sig e)⟩
  intro us k; obtain ⟨mem,_,cl'⟩ := step _ k; refine ⟨cl',?_⟩
  intro x hx; have diff : x ≠ p := by intro eq; subst x; contradiction
  exact ⟨le_rfl,rfl,Function.update_of_ne diff _ _⟩

theorem test (ne : i ≠ j) (h : Focus i j seen q r s bs n) (sig : c.sig = s) {p g f}
    (pick : Pick c bs a (.block g f)) (mem : p ∈ g.ports) (pos : 0 < q p) : (f p).1.sig = s ∧
    Focus i j seen (if g.take then Function.update q p (q p-1) else q)
      (if g.take then Function.update r p (r p+1) else r) s (bs.set a (f p).2) n := by
  obtain ⟨u,sel,e⟩ := pick
  have step (ps) (cl : Clean ps u) : p ∈ ps ∧ (f p).1.sig = s ∧ Clean ps (f p).2 := by
    cases cl with | mk _ _ _ _ he hb =>
      obtain ⟨used,eq⟩ := he _ _ _ e _ mem
      exact ⟨used,eq.trans sig,hb _ _ _ e _ mem⟩
  obtain ⟨ps,cl⟩ := footprint h sel
  refine ⟨(step _ cl).2.1,update h sel ?_ ?_⟩
  · intro us k; obtain ⟨used,_,cl'⟩ := step _ k; refine ⟨cl',?_⟩
    intro x hx; have diff : x ≠ p := by intro eq; subst x; contradiction
    cases g.take <;> simp [diff]
  · intro k tr; exact PairCell.test ne tr sig e mem (by simpa using (step _ k).1) pos

end EulerianLE.PairFocus

namespace EulerianLE.PairParallel
open PairFrame PairFocus PairCell ChunkParallel BranchProgress
variable {d : ℕ} {i j : Fin d} {seen : Prop} {n : ℕ}

def Out (ctx : Env d) := (ctx.store.result,ctx.store.pi)
abbrev Prog (x : ChunkIO d) := chunkProg d .relay x
variable {x : ChunkIO d} {c z : LConfig (Prog x)}

def Paid (i j : Fin d) (seen : Prop) (c : LConfig (Prog x)) := c.consumed i ≤ 2 → c.consumed j ≤ 2 →
  c.sent i = 2 ∧ c.sent j = 2 ∧ c.consumed i = 2 ∧ c.consumed j = 2 ∧ seen

def Record (i j : Fin d) (seen : Prop) (z : LConfig (Prog x)) :=
  ∀ st : RunState d (Store d), z.status = .running st → PairScript.Posted i j st.ctx → seen

def Watching (i j : Fin d) (seen : Prop) (n : ℕ) (ctx : Env d) (bs : List (St d)) (c : LConfig (Prog x)) :=
  ctx.sig = c.sent ∧ Focus i j seen c.queue c.consumed c.sent bs n

private theorem positive {q : Fin d → ℕ} {gs k u g p} (h : fireFrom q gs k = some (u,g,p)) : 0 < q p := by
  induction gs generalizing k with
  | nil => simp [fireFrom] at h
  | cons a gs ih =>
    cases hs : a.select q with
    | none => exact ih (by simpa [fireFrom,hs] using h)
    | some v =>
      simp [fireFrom,hs] at h; obtain ⟨rfl,rfl,rfl⟩ := h
      have ok := List.find?_some hs; simp at ok; omega

theorem advance (ne : i ≠ j) {ctx main bs N}
    (hs : c.status = .running ⟨ctx,main,some bs⟩) (watch : Watching i j seen n ctx bs c) (cap : Capacity bs N)
    (op : c.opStep = some z) (record : Record i j seen z) :
    (∃ ctx', z.status = .running ⟨ctx',main,none⟩ ∧ Paid i j seen z) ∨
    ∃ M < N, ∃ ctx' bs', z.status = .running ⟨ctx',main,some bs'⟩ ∧ Watching i j seen n ctx' bs' z ∧ Capacity bs' M := by
  obtain ⟨sig,focus⟩ := watch
  let st : (Prog x).State := ⟨ctx,main,some bs⟩
  change c.status = .running st at hs
  have ins : Dispatch ctx main bs Out ((Prog x).step st) := dispatch ..
  have next := BranchProgress.advance (code := chunkCode d .relay) (s₀ := Store.fresh x) (out := Out) cap hs op
  simp only [LConfig.opStep,hs] at op; generalize hi : (Prog x).step st = instr at ins op
  cases ins with
  | join empty =>
    cases Option.some.inj op
    obtain ⟨u,sel,_,tr⟩ := focus.here
    obtain rfl := empty u (List.mem_of_getElem? sel)
    exact Or.inl ⟨_,rfl,fun a b => PairCell.done tr a b⟩
  | halt _ _ =>
    cases Option.some.inj op; rcases next with h|⟨_,_,_,_,h,_⟩ <;> cases h
  | tau a w t pick =>
    obtain ⟨m,lt,cap'⟩ := tauLess cap pick
    cases Option.some.inj op; right
    exact ⟨m,lt,w,_,rfl,PairFocus.tau focus sig pick (record _ rfl),cap'⟩
  | send a p w t pick =>
    obtain ⟨m,lt,cap'⟩ := sendLess cap pick
    cases Option.some.inj op; right
    exact ⟨m,lt,w,_,rfl,PairFocus.send ne focus sig pick,cap'⟩
  | test gs sc _ win =>
    cases hf : fireFrom c.queue gs 0 with
    | none => simp [hf] at op
    | some triple =>
      obtain ⟨u,g,p⟩ := triple; obtain ⟨mem,a,f,pick,hsc⟩ := win _ _ _ _ hf
      obtain ⟨m,lt,cap'⟩ := testLess cap pick mem
      have watch' := PairFocus.test ne focus sig pick mem (positive hf)
      cases ht : g.take <;> simp [hf,ht,hsc] at op <;> subst z <;> right <;> refine ⟨m,lt,_,_,rfl,?_,cap'⟩ <;>
        simpa [Watching,ht] using watch'

theorem settled {ctx main bs} (hs : c.status = .running ⟨ctx,main,some bs⟩) (watch : Watching i j seen n ctx bs c)
    (off : c.enabled = false) (a : c.queue i + c.consumed i ≤ 2) (b : c.queue j + c.consumed j ≤ 2) :
    c.queue i + c.consumed i = c.sent j ∧ c.queue j + c.consumed j = c.sent i ∧ (c.sent i = 2 → c.sent j = 2 → seen) := by
  obtain ⟨sig,focus⟩ := watch
  obtain ⟨u,sel,_,tr⟩ := focus.here
  apply still tr sig a b
  by_cases done : bstep ctx u = .finished
  · exact Or.inl done
  right
  simp only [LConfig.enabled,hs] at off
  cases ins : (Prog x).step ⟨ctx,main,some bs⟩ <;> rw [ins] at off <;> try contradiction
  rename_i gs fl sc
  change RunState.step Out ⟨ctx,main,some bs⟩ = .test gs fl sc at ins
  obtain ⟨g,f,eq,hg⟩ := testCovers ins (show Pick ctx bs n (bstep ctx u) from ⟨u,sel,rfl⟩) done
  refine ⟨g,f,eq,?_⟩; intro p mem
  by_contra! full
  have hit := readyGuard g hg c.queue p mem full 0
  cases he : fireFrom c.queue gs 0 with
  | none => contradiction
  | some _ => simp [he] at off

end EulerianLE.PairParallel

namespace EulerianLE.PairParallel
open PairFrame PairFocus PairCell BranchProgress
variable {d : ℕ} {i j : Fin d} {seen : Prop} {n N : ℕ}

private abbrev CodeT (d : ℕ) := Code d (Store d)
private def setResult (s : Store d) := {s with result := .nonLeader}
private def decideEnd : CodeT d := .get fun ctx => if ctx.store.term then .set setResult .halt else .done
private def afterJoin : CodeT d := .set afterRelay decideEnd
private def makeBranches : CodeT d := .get fun ctx => .par (ctx.store.pi.map relayBranch) afterJoin
private def freshCtx (x : ChunkIO d) : Env d := ⟨Store.fresh x,fun _ => 0,fun _ => 0⟩
private def Zero {x : ChunkIO d} (c : LConfig (Prog x)) := ∀ p, c.sent p = 0 ∧ c.consumed p = 0

private inductive After : St d → ℕ → Prop where
  | join : After [.code afterJoin] 4
  | decide : After [.code decideEnd] 3
  | set : After [.code (.set setResult .halt)] 2
  | halt : After [.code .halt] 1
  | done : After [.code .done] 2
  | empty : After [] 1

inductive Shape (i j : Fin d) (seen : Prop) (n : ℕ) {x : ChunkIO d} (c : LConfig (Prog x)) : ℕ → Prop where
  | asleep (hs : c.status = .asleep) (zero : Zero c) : Shape i j seen n c 0
  | start (hs : c.status = .running (Prog x).init) (zero : Zero c) : Shape i j seen n c (17*x.2.length+9)
  | reset (hs : c.status = .running ⟨freshCtx x,[.code (.resetCounters makeBranches)],none⟩) (zero : Zero c) :
      Shape i j seen n c (17*x.2.length+8)
  | get (hs : c.status = .running ⟨freshCtx x,[.code makeBranches],none⟩) (zero : Zero c) :
      Shape i j seen n c (17*x.2.length+7)
  | fork (hs : c.status = .running ⟨freshCtx x,[.code (.par (x.2.map relayBranch) afterJoin)],none⟩) (zero : Zero c) :
      Shape i j seen n c (17*x.2.length+6)
  | par (ctx bs) {m} (hs : c.status = .running ⟨ctx,[.code afterJoin],some bs⟩)
      (watch : Watching i j seen n ctx bs c) (fuel : Capacity bs m) : Shape i j seen n c (m+5)
  | after (ctx stk) {m} (hs : c.status = .running ⟨ctx,stk,none⟩) (code : After stk m) (fin : Paid i j seen c) :
      Shape i j seen n c m
  | completed (o) (hs : c.status = .completed o) (fin : Paid i j seen c) : Shape i j seen n c 0

variable {x : ChunkIO d} {c z : LConfig (Prog x)}

theorem op (hp : IsPairing x.2) (sel : x.2[n]? = some (i,j)) (ne : i ≠ j)
    (inv : Shape i j seen n c N) (step : c.opStep = some z) (record : Record i j seen z) :
    ∃ m < N, Shape i j seen n z m := by
  cases inv with
  | asleep hs _ | completed _ hs _ => simp [LConfig.opStep,hs] at step
  | start hs zero | reset hs zero | get hs zero =>
    rw [LConfig.opStep,hs] at step; change some _ = some z at step; cases Option.some.inj step
    first | exact ⟨_,Nat.lt_succ_self _,.reset rfl zero⟩ | exact ⟨_,Nat.lt_succ_self _,.get rfl zero⟩ | exact ⟨_,Nat.lt_succ_self _,.fork rfl zero⟩
  | fork hs zero =>
    rw [LConfig.opStep,hs] at step; change some _ = some z at step; cases Option.some.inj step
    refine ⟨_,Nat.lt_succ_self _,Shape.par _ _ rfl ⟨?_,PairFocus.initial hp sel ne zero⟩ (BranchProgress.initial _)⟩
    exact funext fun p => (zero p).1.symm
  | par ctx bs hs watch cap =>
    rcases PairParallel.advance ne hs watch cap step record with ⟨w,eq,fin⟩|⟨m,lt,w,b,eq,watch',cap'⟩
    · exact ⟨4,by omega,.after _ _ eq .join fin⟩
    · exact ⟨m+5,by omega,.par _ _ eq watch' cap'⟩
  | after ctx stk hs code fin =>
    cases code with
    | decide =>
      rw [LConfig.opStep,hs] at step; change some _ = some z at step; cases Option.some.inj step
      refine ⟨2,by decide,.after _ _ rfl ?_ fin⟩
      cases ht : ctx.store.term <;> simp [decideEnd,ht] <;> first | exact .set | exact .done
    | join | set | done | halt | empty =>
      rw [LConfig.opStep,hs] at step; change some _ = some z at step; cases Option.some.inj step
      first | exact ⟨3,by decide,.after _ _ rfl .decide fin⟩ | exact ⟨1,by decide,.after _ _ rfl .halt fin⟩ |
        exact ⟨1,by decide,.after _ _ rfl .empty fin⟩ | exact ⟨0,by decide,.completed _ rfl fin⟩

theorem stable (hp : IsPairing x.2) (sel : x.2[n]? = some (i,j)) (ne : i ≠ j)
    (inv : Shape i j seen n c N) (step : LStep _ c z) (record : Record i j seen z) : ∃ m, Shape i j seen n z m := by
  cases step with
  | wake hw => cases inv with
    | asleep _ zero => exact ⟨_,.start rfl zero⟩
    | _ => simp_all
  | deliver p _ => cases inv with
    | asleep hs zero => exact ⟨_,.asleep hs zero⟩
    | start hs zero => exact ⟨_,.start hs zero⟩
    | reset hs zero => exact ⟨_,.reset hs zero⟩
    | get hs zero => exact ⟨_,.get hs zero⟩
    | fork hs zero => exact ⟨_,.fork hs zero⟩
    | par ctx bs hs w fuel => exact ⟨_,.par ctx bs hs ⟨w.1,PairFocus.push w.2 p⟩ fuel⟩
    | after ctx stk hs code fin => exact ⟨_,.after ctx stk hs code fin⟩
    | completed o hs fin => exact ⟨_,.completed o hs fin⟩
  | op _ e => obtain ⟨m,_,h⟩ := op hp sel ne inv e record; exact ⟨m,h⟩

theorem bounds (inv : Shape i j seen n c N) (l : c.consumed i ≤ 2) (r : c.consumed j ≤ 2) :
    c.sent j ≤ c.consumed i ∧ c.sent i ≤ c.consumed j := by
  cases inv with
  | asleep _ z | start _ z | reset _ z | get _ z | fork _ z => simp [(z i).1,(z j).1]
  | par _ _ _ w _ => obtain ⟨_,_,_,tr⟩ := w.2.here; exact PairCell.safe tr l r
  | after _ _ _ _ fin | completed _ _ fin => obtain ⟨a,b,f,g,_⟩ := fin l r; omega

theorem quiet (inv : Shape i j seen n c N) (awake : c.status ≠ .asleep) (off : c.enabled = false)
    (a : c.queue i + c.consumed i ≤ 2) (b : c.queue j + c.consumed j ≤ 2) :
    c.queue i + c.consumed i = c.sent j ∧ c.queue j + c.consumed j = c.sent i ∧ (c.sent i = 2 → c.sent j = 2 → seen) := by
  cases inv with
  | asleep hs _ => contradiction
  | start hs _ | reset hs _ | get hs _ | fork hs _ => rw [LConfig.enabled,hs] at off; contradiction
  | par _ _ hs w _ => exact settled hs w off a b
  | after _ _ _ _ fin | completed _ _ fin =>
    obtain ⟨u,v,w,z,yes⟩ := fin (by omega) (by omega); exact ⟨by omega,by omega,fun _ _ => yes⟩

end EulerianLE.PairParallel

namespace EulerianLE
namespace FairFIFO

variable {G : Network} {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)} {tag : Tag P}
variable {c z : Config G P}

theorem asleepStep (e : Event G) (h : c.step tag e = some z) (v : G.V) :
    z.status v = .asleep ↔ c.status v = .asleep ∧ e ≠ .wake v := by
  by_cases hv : v = LocalHistory.site e
  · subst v; cases e with
    | deliver p =>
      simp only [Config.step] at h; repeat' split at h
      all_goals first | contradiction | (cases h; simp)
    | wake v =>
      simp only [Config.step] at h; repeat' split at h
      all_goals first | contradiction | (cases h; simp [LocalHistory.site, Function.update])
    | op v =>
      simp only [Config.step] at h; repeat' split at h
      all_goals first | contradiction | (cases h; simp_all [LocalHistory.site, Function.update])
  · have eq := congrArg LConfig.status (LocalHistory.away e h v hv fun _ => 0)
    change z.status v = c.status v at eq
    have ne : e ≠ .wake v := fun he => hv (by rw [he]; rfl)
    simp [eq,ne]

theorem asleepIff (ρ : Run P tag) (t : Nat) (v : G.V) :
    (ρ.cfg t).status v = .asleep ↔ ∀ k < t, ρ.ev k ≠ some (.wake v) := by
  induction t with
  | zero => simp [ρ.start,Config.init]
  | succ t ih =>
    have heq : (∀ k < t+1, ρ.ev k ≠ some (.wake v)) ↔ (∀ k < t, ρ.ev k ≠ some (.wake v)) ∧ ρ.ev t ≠ some (.wake v) := by
      constructor
      · exact fun h => ⟨fun k hk => h k (by omega),h t (by omega)⟩
      · rintro ⟨h,h'⟩ k hk; rcases lt_or_eq_of_le (show k ≤ t by omega) with lt|rfl; exact h _ lt; exact h'
    rw [heq, ← ih]
    have h := ρ.next t; cases he : ρ.ev t with
    | none => rw [he] at h; simp [h.1]
    | some e => rw [he] at h; simpa using asleepStep e h v
end FairFIFO
end EulerianLE

namespace EulerianLE.PairEvaluation
open PairParallel PairProjection PairScript LocalHistory
variable {d : ℕ} {P : NodeProg d (ChunkIO d)}
abbrev Hist (P : NodeProg d (ChunkIO d)) := ℕ → (Fin d → ℕ) → LConfig P

structure Execution (f : Hist P) : Prop where
  init : f 0 (fun _ => 0) = LConfig.init P
  next : ∀ t a, ∃ b, f (t+1) b = f t a ∨ LStep P (f t a) (f (t+1) b)
  go : ∀ t a, (f t a).enabled = true → ∃ b, (f t a).opStep = some (f (t+1) b)
  awake : ∃ t, ∀ u, t ≤ u → ∀ a, (f u a).status ≠ .asleep
  vals : ∀ t a, (f t a).sent = (f t 0).sent ∧ (f t a).consumed = (f t 0).consumed ∧ (f t a).queue = (f t 0).queue

structure Result (i j : Fin d) (seen : Prop) (f : Hist P) : Prop where
  safe : ∀ t, (f t 0).consumed i ≤ 2 → (f t 0).consumed j ≤ 2 →
    (f t 0).sent j ≤ (f t 0).consumed i ∧ (f t 0).sent i ≤ (f t 0).consumed j
  later : ∀ t, ∃ u, t ≤ u ∧ ((f u 0).queue i + (f u 0).consumed i ≤ 2 →
    (f u 0).queue j + (f u 0).consumed j ≤ 2 →
    (f u 0).queue i + (f u 0).consumed i = (f u 0).sent j ∧
    (f u 0).queue j + (f u 0).consumed j = (f u 0).sent i ∧
    ((f u 0).sent i = 2 → (f u 0).sent j = 2 → seen))

theorem evaluate {x : ChunkIO d} {i j : Fin d} {seen : Prop} {f : Hist P} (ex : Execution f)
    (hp : IsPairing x.2) (mem : (i,j) ∈ x.2) (ne : i ≠ j) {code : Code d (Store d)}
    (text : P = code.prog (Store.fresh x) Out) (relay : code = chunkCode d .relay)
    (post : ∀ t a st, (f t a).status = .running st →
      ∀ w : RunState d (Store d), HEq st w → Posted i j w.ctx → seen) : Result i j seen f := by
  subst code; subst P
  obtain ⟨n,lt,eq⟩ := List.mem_iff_getElem.mp mem
  have sel : x.2[n]? = some (i,j) := by simp [lt,eq]
  have recd (t a) : Record i j seen (f t a) := fun st h => post t a _ h st HEq.rfl
  have reach (t) : ∃ a N, Shape i j seen n (f t a) N := by
    induction t with
    | zero => refine ⟨fun _ => 0,0,?_⟩; rw [ex.init]; exact .asleep rfl (fun _ => ⟨rfl,rfl⟩)
    | succ t ih =>
      obtain ⟨a,N,inv⟩ := ih; obtain ⟨b,same|step⟩ := ex.next t a
      · exact ⟨b,N,same.symm ▸ inv⟩
      · exact ⟨b,stable hp sel ne inv step (recd _ _)⟩
  have settle (N t a) (inv : Shape i j seen n (f t a) N) :
      ∃ u b M, t ≤ u ∧ Shape i j seen n (f u b) M ∧ (f u b).enabled = false := by
    induction N using Nat.strong_induction_on generalizing t a with
    | h N ih =>
      cases en : (f t a).enabled with
      | false => exact ⟨t,a,N,le_rfl,inv,en⟩
      | true =>
        obtain ⟨b,step⟩ := ex.go t a en
        obtain ⟨M,less,inv'⟩ := op hp sel ne inv step (recd _ _)
        obtain ⟨u,w,K,le,hu⟩ := ih M less (t+1) b inv'
        exact ⟨u,w,K,by omega,hu⟩
  constructor
  · intro t; obtain ⟨a,_,inv⟩ := reach t; obtain ⟨s,r,_⟩ := ex.vals t a
    simpa only [s,r] using bounds inv
  · intro t; obtain ⟨w,awake⟩ := ex.awake
    obtain ⟨a,N,inv⟩ := reach (max t w)
    obtain ⟨u,b,_,le,inv',off⟩ := settle N _ _ inv
    obtain ⟨s,r,q⟩ := ex.vals u b
    refine ⟨u,by omega,?_⟩
    simpa only [s,r,q] using quiet inv' (awake u (by omega) b) off

variable {G : Network} {A : ∀ v, NodeProg (G.deg v) (CIO G v)} {tag : Tag A}

theorem execution (ρ : Run A tag) (fair : IsFair ρ) (v : G.V) : Execution (fun t a => view (ρ.cfg t) v a) := by
  constructor
  · rw [ρ.start]; rfl
  · intro t a; have h := ρ.next t
    cases he : ρ.ev t with
    | none => rw [he] at h; exact ⟨a,Or.inl (by rw [h.1])⟩
    | some e => rw [he] at h; exact transition v e h a
  · intro t a en
    have h := ρ.next t; rw [SchedulerGate.nextOp ρ t v ((LocalHistory.viewEnabled _ _ a).symm.trans en)] at h
    exact operation v h a
  · obtain ⟨t,awake⟩ := fair.1 v
    refine ⟨t,?_⟩; intro u tu a hu; apply awake
    exact (FairFIFO.asleepIff ρ t v).mpr fun k kt => (FairFIFO.asleepIff ρ u v).mp hu k (by omega)
  · exact fun _ _ => ⟨rfl,rfl,rfl⟩

end EulerianLE.PairEvaluation

namespace EulerianLE
namespace PulseAccounting

variable {G : Network} {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)}
variable {tag : Tag P} {c z : Config G P}

theorem firedLength {deg : Nat} {q : Fin deg → Nat} {gs : List (Guard deg)}
    {k n g i} (h : fireFrom q gs k = some (n,g,i)) : max g.need 1 ≤ q i := by
  induction gs generalizing k with
  | nil => simp [fireFrom] at h
  | cons a gs ih =>
    cases hs : a.select q with
    | none => exact ih (by simpa [fireFrom, hs] using h)
    | some j =>
      simp [fireFrom, hs] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      have hp := List.find?_some hs
      simp at hp
      exact max_le hp.2.1 hp.2.2

private def Ledger (c : Config G P) : Prop := ∀ p : G.Port,
  c.consumed p + (c.queue p).length + (c.transit p).length = c.sent (G.link p)

private theorem stepLedger (e : Event G) (h : c.step tag e = some z) (bal : Ledger c) : Ledger z := by
  cases e with
  | wake v =>
    unfold Config.step at h; repeat' split at h
    all_goals first | contradiction | (cases h; exact bal)
  | deliver p =>
    cases ht : c.transit p with
    | nil => simp [Config.step, ht] at h
    | cons a tl =>
      by_cases quiet : c.Quiet
      · simp [Config.step, ht, quiet] at h; subst z
        intro q; by_cases eq : q = p
        · subst q; have hb := bal p; simp [ht] at hb
          simp [Function.update]; omega
        · simpa [Function.update, eq] using bal q
      · simp [Config.step, ht, quiet] at h
  | op v =>
    cases hs : c.status v with
    | asleep | completed => simp [Config.step, hs] at h
    | running s =>
      cases hi : (P v).step s with
      | send i n =>
        simp [Config.step, hs, hi] at h; subst z
        intro p
        by_cases hp : p = G.link ⟨v,i⟩
        · subst p
          have hb := bal (G.link ⟨v,i⟩)
          rw [G.link_involutive] at hb
          simp only [G.link_involutive ⟨v,i⟩, Function.update_self, List.length_append, List.length_singleton]; omega
        · have hq : G.link p ≠ ⟨v,i⟩ := by
            intro he; exact hp ((G.link_involutive p).symm.trans (congrArg G.link he))
          simpa [Function.update, hp, hq] using bal p
      | tau | complete => simp [Config.step, hs, hi] at h; subst z; exact bal
      | test gs fl sc =>
        cases hf : fireFrom (c.lens v) gs 0 with
        | none => cases fl <;> simp [Config.step, hs, hi, hf] at h; subst z; exact bal
        | some triple =>
          obtain ⟨n,g,i⟩ := triple
          cases hg : g.take with
          | false => simp [Config.step, hs, hi, hf, hg] at h; subst z; exact bal
          | true =>
            simp [Config.step, hs, hi, hf, hg] at h; subst z
            intro q; by_cases eq : q = ⟨v,i⟩
            · subst q
              have hk := firedLength hf
              simp only [Config.lens] at hk
              have hb := bal ⟨v,i⟩
              simp [Function.update]; omega
            · simpa [Function.update, eq] using bal q

/-- The exact per-port conservation identity, at arbitrary times and under
arbitrary tags. No fairness, termination or graph simplicity is needed. -/
theorem ledger (ρ : Run P tag) (t : Nat) (p : G.Port) :
    (ρ.cfg t).consumed p + ((ρ.cfg t).queue p).length + ((ρ.cfg t).transit p).length =
      (ρ.cfg t).sent (G.link p) := by
  suffices Ledger (ρ.cfg t) from this p
  induction t with
  | zero => rw [ρ.start]; simp [Ledger, Config.init]
  | succ t ih =>
    have h := ρ.next t
    cases he : ρ.ev t with
    | none => rw [he] at h; rw [h.1]; exact ih
    | some e => rw [he] at h; exact stepLedger e h ih

end PulseAccounting
end EulerianLE

namespace EulerianLE.EdgeBudget
variable {G : Network}
section Monotone
variable {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)} {tg : Tag P} {c z : Config G P}

theorem sentMono (e : Event G) (h : c.step tg e = some z) (p : G.Port) : c.sent p ≤ z.sent p := by
  cases e <;> simp only [Config.step] at h <;> repeat' split at h
  all_goals first | contradiction | (cases h; first | exact le_rfl | (simp only [Function.update_apply]; split <;> simp_all))
end Monotone
end EulerianLE.EdgeBudget

namespace EulerianLE
namespace QuietExit

variable {G : Network} {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)} {tag : Tag P}
variable {c z : Config G P}

theorem sentMono (ρ : Run P tag) {t u : ℕ} (htu : t ≤ u) (p : G.Port) :
    (ρ.cfg t).sent p ≤ (ρ.cfg u).sent p := by
  induction u, htu using Nat.le_induction with
  | base => exact le_rfl
  | succ u _ ih =>
    have h := ρ.next u; cases he : ρ.ev u with
    | none => rw [he] at h; rwa [h.1]
    | some e => rw [he] at h; exact ih.trans (EdgeBudget.sentMono e h p)

end QuietExit
end EulerianLE

namespace EulerianLE.TrailWire

variable {G : Network} {O : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (O v)} {tag : Tag P}

open scoped Classical

private theorem transitStep {c z : Config G P} {e} (hs : c.step tag e = some z) (p : G.Port) :
    (z.transit p).length + c.sent (G.link p) + (if e = .deliver p then 1 else 0) =
      (c.transit p).length + z.sent (G.link p) ∧
    (e = .deliver p → c.transit p ≠ []) := by
  classical
  cases e with
  | wake v =>
    simp only [Config.step] at hs; repeat' split at hs
    all_goals first | contradiction | (cases hs; simp)
  | deliver q =>
    cases ht : c.transit q with
    | nil => simp [Config.step,ht] at hs
    | cons a tl =>
      by_cases quiet : c.Quiet
      · simp [Config.step,ht,quiet] at hs; subst z
        by_cases eq : p = q
        · subst q; simp [ht]; omega
        · simp [Function.update,eq,Ne.symm eq]
      · simp [Config.step,ht,quiet] at hs
  | op v =>
    cases st : c.status v with
    | asleep | completed => simp [Config.step,st] at hs
    | running s =>
      cases hi : (P v).step s with
      | send i n =>
        simp [Config.step,st,hi] at hs; subst z
        by_cases hp : p = G.link ⟨v,i⟩
        · subst p; simp [G.link_involutive ⟨v,i⟩]; omega
        · have hq : G.link p ≠ ⟨v,i⟩ := by
            intro he; exact hp ((G.link_involutive p).symm.trans (congrArg G.link he))
          simp [Function.update,hp,hq]
      | tau | complete | test =>
        simp only [Config.step,st,hi] at hs; repeat' split at hs
        all_goals first | contradiction | (cases hs; simp)

theorem wire (ρ : Run P tag) (p : G.Port) (t : ℕ) :
    (ρ.cfg t).delivered p + ((ρ.cfg t).transit p).length = (ρ.cfg t).sent (G.link p) := by
  simpa [Config.delivered, Nat.add_comm ((ρ.cfg t).queue p).length] using PulseAccounting.ledger ρ t p

theorem lag (ρ : Run P tag) (p : G.Port) (t : ℕ) :
    (ρ.cfg t).delivered p ≤ (ρ.cfg (t+1)).delivered p ∧
    (ρ.cfg (t+1)).delivered p ≤ (ρ.cfg t).sent (G.link p) ∧
    (ρ.ev t = some (.deliver p) → (ρ.cfg t).delivered p < (ρ.cfg (t+1)).delivered p) := by
  have a := wire ρ p t
  have b := wire ρ p (t+1)
  have h := ρ.next t
  cases he : ρ.ev t with
  | none => rw [he] at h; rw [h.1]; simp; omega
  | some e =>
    rw [he] at h
    obtain ⟨eq,ne⟩ := transitStep h p
    by_cases hd : e = .deliver p
    · have : 0 < ((ρ.cfg t).transit p).length := List.length_pos_iff.mpr (ne hd)
      rw [if_pos hd] at eq; omega
    · rw [if_neg hd] at eq; simp only [Option.some.injEq,hd,false_implies,and_true]; omega

theorem mono (ρ : Run P tag) (p : G.Port) : Monotone fun t => (ρ.cfg t).delivered p :=
  monotone_nat_of_le_succ fun t => (lag ρ p t).1

theorem arrive (ρ : Run P tag) (fair : IsFair ρ) (p : G.Port) (t : ℕ) :
    ∃ u, (ρ.cfg t).sent (G.link p) ≤ (ρ.cfg u).delivered p := by
  suffices ∀ k, k ≤ (ρ.cfg t).sent (G.link p) → ∃ u, t ≤ u ∧ k ≤ (ρ.cfg u).delivered p by
    obtain ⟨u,_,hu⟩ := this _ le_rfl; exact ⟨u,hu⟩
  intro k
  induction k with
  | zero => exact fun _ => ⟨t,le_rfl,Nat.zero_le _⟩
  | succ k ih =>
    intro hk
    obtain ⟨u,tu,hk'⟩ := ih (by omega)
    by_cases full : k+1 ≤ (ρ.cfg u).delivered p
    · exact ⟨u,tu,full⟩
    have bal := wire ρ p u
    have sent := QuietExit.sentMono ρ tu (G.link p)
    have ne : (ρ.cfg u).transit p ≠ [] := List.length_pos_iff.mp (by omega)
    obtain ⟨v,uv,ev⟩ := fair.2 u p ne
    exact ⟨v+1,by omega,Nat.succ_le_of_lt (lt_of_le_of_lt (hk'.trans (mono ρ p uv)) ((lag ρ p v).2.2 ev))⟩

end EulerianLE.TrailWire

namespace EulerianLE.TrailTransfer

variable {G : Network} {pp : ∀ v, Pairs (G.deg v)} {nr : G.V → Bool}

inductive Route (pp : ∀ v, Pairs (G.deg v)) (nr : G.V → Bool) : G.Port → G.Port → List G.Port → Prop
  | edge (p) : Route pp nr p (G.link p) []
  | relay {p q y ys} : G.link p = y → nr y.1 = false → Route pp nr (partner pp y) q ys →
      Route pp nr p q (y :: ys)

theorem route {n : ℕ} {p q : G.Port} {ys} (h : trailAux nr pp n (G.link p) = (ys,some q)) :
    Route pp nr p q ys := by
  induction n generalizing p ys with
  | zero => simp [trailAux] at h
  | succ n ih =>
    rw [trailAux] at h
    split at h
    · cases h; exact .edge _
    · rename_i hn
      cases he : trailAux nr pp n (G.link (partner pp (G.link p))) with
      | mk zs z =>
        rw [he] at h; cases h
        exact .relay rfl (Bool.eq_false_iff.mpr hn) (ih he)

variable {O : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (O v)} {tag : Tag P}
variable (ρ : Run P tag)

abbrev S (p : G.Port) (t : ℕ) := (ρ.cfg t).sent p
abbrev D (p : G.Port) (t : ℕ) := (ρ.cfg t).delivered p
abbrev C (p : G.Port) (t : ℕ) := (ρ.cfg t).consumed p

def Covers (f g : ℕ → ℕ) : Prop := ∀ t, ∃ u, f t ≤ g u

theorem Covers.trans {f g h : ℕ → ℕ} (a : Covers f g) (b : Covers g h) : Covers f h := by
  intro t; obtain ⟨u,hu⟩ := a t; obtain ⟨v,hv⟩ := b u; exact ⟨v,hu.trans hv⟩

/-- The pair contract only talks about traffic at the two ports of this pair. -/
structure PairLaw (a b : G.Port) : Prop where
  safe : ∀ t, C ρ a t ≤ 2 → C ρ b t ≤ 2 → S ρ b t ≤ C ρ a t ∧ S ρ a t ≤ C ρ b t
  live : (∀ t, D ρ a t ≤ 2 ∧ D ρ b t ≤ 2) → Covers (D ρ a) (S ρ b) ∧ Covers (D ρ b) (S ρ a)

variable {p q : G.Port} {ys : List G.Port}

theorem cut (path : Route pp nr p q ys) (t : ℕ) (fwd : ForwardsAway ρ pp ys t) :
    S ρ (G.link q) t ≤ S ρ p t ∧ S ρ (G.link p) t ≤ S ρ q t ∧
    ∀ y ∈ ys, S ρ (G.link y) t ≤ S ρ p t ∧ S ρ (G.link (partner pp y)) t ≤ S ρ q t := by
  have wire (z : G.Port) : C ρ z t ≤ S ρ (G.link z) t := by
    have := PulseAccounting.ledger ρ t z; unfold C S; omega
  induction path with
  | edge p => simp [G.link_involutive p]
  | @relay p q y ys link _ _ ih =>
    subst y
    obtain ⟨left,right,inner⟩ := ih (fun z hz => fwd z (List.mem_cons_of_mem _ hz))
    obtain ⟨a,b⟩ := fwd _ List.mem_cons_self
    have l := a.trans (wire (G.link p)); rw [G.link_involutive] at l
    refine ⟨left.trans l,b.trans ((wire _).trans right),?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | mem
    · rw [G.link_involutive]; exact ⟨le_rfl,right⟩
    · exact ⟨(inner z mem).1.trans l,(inner z mem).2⟩

theorem bounded (path : Route pp nr p q ys) (localLaw : ∀ y ∈ ys, PairLaw ρ y (partner pp y))
    (t : ℕ) (left : S ρ p t ≤ 2) (right : S ρ q t ≤ 2) : ForwardsAway ρ pp ys t := by
  induction t with
  | zero => intro y hy; rw [ρ.start]; exact ⟨le_rfl,le_rfl⟩
  | succ t ih =>
    have prev := ih ((QuietExit.sentMono ρ (Nat.le_succ t) p).trans left)
      ((QuietExit.sentMono ρ (Nat.le_succ t) q).trans right)
    intro y hy
    have h := (cut ρ path t prev).2.2 y hy
    have past (z : G.Port) : C ρ z (t+1) ≤ S ρ (G.link z) t :=
      (Nat.le_add_left _ _).trans (TrailWire.lag ρ z t).2.1
    exact (localLaw y hy).safe _ ((past y).trans (h.1.trans ((QuietExit.sentMono ρ (Nat.le_succ t) p).trans left)))
      ((past _).trans (h.2.trans ((QuietExit.sentMono ρ (Nat.le_succ t) q).trans right)))

private theorem through (fair : IsFair ρ) (path : Route pp nr p q ys)
    (progress : ∀ y ∈ ys, Covers (D ρ y) (S ρ (partner pp y)) ∧ Covers (D ρ (partner pp y)) (S ρ y)) :
    Covers (S ρ p) (D ρ q) ∧ Covers (S ρ q) (D ρ p) ∧
    ∀ y ∈ ys, Covers (S ρ p) (S ρ (partner pp y)) ∧ Covers (S ρ q) (S ρ y) := by
  have edge (z : G.Port) : Covers (S ρ (G.link z)) (D ρ z) := TrailWire.arrive ρ fair z
  have rev (z : G.Port) : Covers (S ρ z) (D ρ (G.link z)) := by
    have h := edge (G.link z); rwa [G.link_involutive] at h
  induction path with
  | edge p => exact ⟨rev p,edge p,by simp⟩
  | @relay p q y ys link _ _ ih =>
    subst y
    obtain ⟨left,right,inner⟩ := ih (fun z hz => progress z (List.mem_cons_of_mem _ hz))
    obtain ⟨a,b⟩ := progress _ List.mem_cons_self
    have l := (rev p).trans a
    have r := right.trans b
    refine ⟨l.trans left,r.trans (edge p),?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | mem
    · exact ⟨l,r⟩
    · exact ⟨l.trans (inner z mem).1,(inner z mem).2⟩

theorem transfer (fair : IsFair ρ) (path : Route pp nr p q ys)
    (law : ∀ y ∈ ys, PairLaw ρ y (partner pp y)) :
    (∀ t, S ρ p t ≤ 2 → S ρ q t ≤ 2 → ForwardsAway ρ pp ys t ∧ D ρ q t ≤ S ρ p t ∧ D ρ p t ≤ S ρ q t) ∧
    ((∀ t, S ρ p t ≤ 2 ∧ S ρ q t ≤ 2) → ActsAsEdge ρ pp p q ys ∧
     ((∃ t, S ρ p t = 2 ∧ S ρ q t = 2) → ∀ y ∈ ys, ∃ t, ∀ u, t ≤ u →
        C ρ y u = 2 ∧ S ρ (partner pp y) u = 2 ∧ C ρ (partner pp y) u = 2 ∧ S ρ y u = 2)) := by
  have wire (z : G.Port) (t : ℕ) : D ρ z t ≤ S ρ (G.link z) t := by
    have := TrailWire.wire ρ z t; unfold D S; omega
  have safe (t : ℕ) (l : S ρ p t ≤ 2) (r : S ρ q t ≤ 2) := bounded ρ path law t l r
  have ends (t : ℕ) (l : S ρ p t ≤ 2) (r : S ρ q t ≤ 2) : D ρ q t ≤ S ρ p t ∧ D ρ p t ≤ S ρ q t := by
    have h := cut ρ path t (safe t l r); exact ⟨(wire _ _).trans h.1,(wire _ _).trans h.2.1⟩
  refine ⟨fun t l r => ⟨safe t l r,ends t l r⟩,?_⟩
  intro cap
  have fwd t := safe t (cap t).1 (cap t).2
  have inputs (y) (hy : y ∈ ys) (t) : D ρ y t ≤ 2 ∧ D ρ (partner pp y) t ≤ 2 := by
    have h := (cut ρ path t (fwd t)).2.2 y hy
    exact ⟨(wire _ _).trans (h.1.trans (cap t).1),(wire _ _).trans (h.2.trans (cap t).2)⟩
  obtain ⟨a,b,mid⟩ := through ρ fair path (fun y hy => (law y hy).live (inputs y hy))
  refine ⟨⟨a,b,fun t => ends t (cap t).1 (cap t).2,fwd⟩,?_⟩
  rintro ⟨t,l,r⟩ y hy
  obtain ⟨u,hu⟩ := (mid y hy).1 t
  obtain ⟨v,hv⟩ := (mid y hy).2 t
  rw [l] at hu; rw [r] at hv
  refine ⟨max u v,?_⟩
  intro s hs
  have lo := hu.trans (QuietExit.sentMono ρ (show u ≤ s by omega) (partner pp y))
  have ro := hv.trans (QuietExit.sentMono ρ (show v ≤ s by omega) y)
  obtain ⟨li,ri⟩ := inputs y hy s
  obtain ⟨lf,rf⟩ := fwd s y hy
  unfold D Config.delivered at li ri; unfold C S; omega

end EulerianLE.TrailTransfer

namespace EulerianLE.PairBridge
open TrailTransfer PairEvaluation LocalHistory
variable {d : ℕ}

private theorem paired (xs : Pairs d) (i : Fin d) (nd : (xs.flatMap fun a => [a.1,a.2]).Nodup)
    (mem : i ∈ xs.flatMap fun a => [a.1,a.2]) :
    ∃ j, otherEnd xs i = some j ∧ i ≠ j ∧ ((i,j) ∈ xs ∨ (j,i) ∈ xs) := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨u,v⟩ := a
    change (u::v::xs.flatMap fun a => [a.1,a.2]).Nodup at nd
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    by_cases l : u=i
    · subst u; exact ⟨v,by simp [otherEnd,List.findSome?],nd.1.1,Or.inl List.mem_cons_self⟩
    by_cases r : v=i
    · subst v; exact ⟨u,by simp [otherEnd,List.findSome?,l],Ne.symm l,Or.inr List.mem_cons_self⟩
    obtain ⟨j,hit,ne,e⟩ := ih nd.2.2 (by simpa [Ne.symm l,Ne.symm r] using mem)
    exact ⟨j,by simpa [otherEnd,List.findSome?,l,r] using hit,ne,
      e.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)⟩

variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
variable (ρ : Run ((roundAlg G ids r).progs x) (stdTag _))

def Output (p : G.Port) : Prop := ∃ t st, roundStoreAt ρ p.1 t = some st ∧ st.qout p.2 = some (.one false)

def Contract (p q : G.Port) : Prop := PairLaw ρ p q ∧
  ((∀ t, D ρ p t ≤ 2 ∧ D ρ q t ≤ 2) → (∃ t, S ρ p t = 2 ∧ S ρ q t = 2) → Output ρ p ∧ Output ρ q)

private theorem flip {p q} (h : Contract ρ p q) : Contract ρ q p := by
  obtain ⟨law,res⟩ := h
  refine ⟨⟨fun t a b => (law.safe t b a).symm,fun lim => (law.live (fun t => (lim t).symm)).symm⟩,?_⟩
  rintro lim ⟨t,a,b⟩; exact (res (fun t => (lim t).symm) ⟨t,b,a⟩).symm

private theorem branch (fair : IsFair ρ) (hx : ValidConfig G ids r x) (v : G.V)
    (relay : ¬ NonRelay G ids r v) {i j : Fin (G.deg v)} (mem : (i,j) ∈ (x v).2) (ne : i ≠ j) :
    Contract ρ ⟨v,i⟩ ⟨v,j⟩ := by
  let p : G.Port := ⟨v,i⟩; let q : G.Port := ⟨v,j⟩
  have kind : chunkKind r (ids v) = .relay := by unfold NonRelay at relay; unfold chunkKind; split_ifs <;> first | rfl | omega
  have result : PairEvaluation.Result i j (Output ρ p ∧ Output ρ q) (fun t a => view (ρ.cfg t) v a) := by
    refine evaluate (execution ρ fair v) (hx.1 v) mem ne (code := chunkCode _ (chunkKind r (ids v))) rfl (by rw [kind]) ?_
    intro t a st hs w hw ok
    have eq : (st : RunState (G.deg v) (Store (G.deg v))) = w := eq_of_heq hw; subst w
    change (ρ.cfg t).status v = .running st at hs
    have out : roundStoreAt ρ v t = some (st : RunState (G.deg v) (Store (G.deg v))).ctx.store := by
      simp [roundStoreAt,hs]
    exact ⟨⟨t,_,out,ok.1⟩,⟨t,_,out,ok.2⟩⟩
  have reach (lim : ∀ t, D ρ p t ≤ 2 ∧ D ρ q t ≤ 2) (t : ℕ) :
      ∃ u, t ≤ u ∧ D ρ p u = S ρ q u ∧ D ρ q u = S ρ p u ∧
        (S ρ p u = 2 → S ρ q u = 2 → Output ρ p ∧ Output ρ q) := by
    obtain ⟨u,tu,h⟩ := result.later t; exact ⟨u,tu,h (lim u).1 (lim u).2⟩
  refine ⟨⟨result.safe,?_⟩,?_⟩
  · intro lim; constructor <;> intro t <;> obtain ⟨u,tu,a,b,_⟩ := reach lim t
    · exact ⟨u,(TrailWire.mono ρ p tu).trans a.le⟩
    · exact ⟨u,(TrailWire.mono ρ q tu).trans b.le⟩
  · rintro lim ⟨t,a,b⟩
    obtain ⟨u,tu,l,w,h⟩ := reach lim t
    have hp : S ρ p t ≤ S ρ p u := QuietExit.sentMono ρ tu p
    have hq : S ρ q t ≤ S ρ q u := QuietExit.sentMono ρ tu q
    exact h (le_antisymm (w.ge.trans (lim u).2) (a.ge.trans hp))
      (le_antisymm (l.ge.trans (lim u).1) (b.ge.trans hq))

theorem onPath (fair : IsFair ρ) (hx : ValidConfig G ids r x) {p q ys}
    (path : Route (pairsOf G x) (fun u => decide (NonRelay G ids r u)) p q ys) :
    ∀ y ∈ ys, Contract ρ y (partner (pairsOf G x) y) := by
  induction path with
  | edge => simp
  | @relay p q y ys _ nr _ ih =>
    intro z hz; rcases List.mem_cons.mp hz with first | tail
    · subst z; obtain ⟨v,i⟩ := y
      have hp := hx.1 v
      have mem := hp.mem_iff.mpr (List.mem_finRange i)
      obtain ⟨j,hit,ne,edge⟩ := paired (x v).2 i (hp.nodup_iff.mpr (List.nodup_finRange _)) mem
      have nrv : ¬ NonRelay G ids r v := of_decide_eq_false nr
      have mate : partner (pairsOf G x) (⟨v,i⟩ : G.Port) = ⟨v,j⟩ := by simp [partner,pairsOf,hit]
      rw [mate]
      rcases edge with a|a
      · exact branch ρ fair hx v nrv a ne
      · exact flip ρ (branch ρ fair hx v nrv a ne.symm)
    · exact ih z tail

end EulerianLE.PairBridge

namespace EulerianLE.PairBridge
open TrailTransfer

theorem edgeLaw (G : Network) (hG : G.IsEulerian) (ids : G.V → ℕ) (hid : Function.Injective ids)
    (r : ℕ) (hr : 1 ≤ r) (x : ∀ u, CIO G u) (hx : ValidConfig G ids r x)
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) (hρ : IsFair ρ)
    (p q : G.Port) (hp : NonRelay G ids r p.1)
    (hq : succPort ids r (pairsOf G x) p = some q) :
    (∀ t, (ρ.cfg t).sent p ≤ 2 → (ρ.cfg t).sent q ≤ 2 →
      ForwardsAway ρ (pairsOf G x) (relayTrail ids r (pairsOf G x) p).1 t ∧
      (ρ.cfg t).delivered q ≤ (ρ.cfg t).sent p ∧ (ρ.cfg t).delivered p ≤ (ρ.cfg t).sent q) ∧
    ((∀ t, (ρ.cfg t).sent p ≤ 2 ∧ (ρ.cfg t).sent q ≤ 2) →
      ActsAsEdge ρ (pairsOf G x) p q (relayTrail ids r (pairsOf G x) p).1) ∧
    ((∀ t, (ρ.cfg t).sent p ≤ 2 ∧ (ρ.cfg t).sent q ≤ 2) →
      (∃ t, (ρ.cfg t).sent p = 2 ∧ (ρ.cfg t).sent q = 2) →
      ∀ y ∈ (relayTrail ids r (pairsOf G x) p).1,
        (∃ t, ∀ t', t ≤ t' →
          (ρ.cfg t').consumed y = 2 ∧ (ρ.cfg t').sent (partner (pairsOf G x) y) = 2 ∧
          (ρ.cfg t').consumed (partner (pairsOf G x) y) = 2 ∧ (ρ.cfg t').sent y = 2) ∧
        ∃ t st, roundStoreAt ρ y.1 t = some st ∧ st.qout y.2 = some (.one false)) := by
  let pp := pairsOf G x
  let ys := (relayTrail ids r pp p).1
  have trail : relayTrail ids r pp p = (ys,some q) :=
    Prod.ext rfl hq
  have path : Route pp (fun u => decide (NonRelay G ids r u)) p q ys := route trail
  have law := onPath ρ hρ hx path
  obtain ⟨safe,progress⟩ := transfer ρ hρ path (fun y hy => (law y hy).1)
  refine ⟨safe,fun cap => (progress cap).1,?_⟩
  intro cap full y hy
  obtain ⟨t,stable⟩ := (progress cap).2 full y hy
  refine ⟨⟨t,stable⟩,?_⟩
  have lim (u : ℕ) : D ρ y u ≤ 2 ∧ D ρ (partner pp y) u ≤ 2 := by
    have fwd := (safe u (cap u).1 (cap u).2).1
    have h := (cut ρ path u fwd).2.2 y hy
    have wire (a : G.Port) : D ρ a u ≤ S ρ (G.link a) u := by
      have := TrailWire.wire ρ a u; unfold D S; omega
    exact ⟨(wire _).trans (h.1.trans (cap u).1),(wire _).trans (h.2.trans (cap u).2)⟩
  obtain ⟨_,l,_,r'⟩ := stable t le_rfl
  exact ((law y hy).2 lim ⟨t,r',l⟩).1

end EulerianLE.PairBridge

namespace EulerianLE.TrailMate
open Function
variable {G : Network} {pp : ∀ v, Pairs (G.deg v)} {ids : G.V → ℕ} {r : ℕ}

private theorem both {d : ℕ} (xs : Pairs d) (i : Fin d) (nd : (xs.flatMap fun a => [a.1,a.2]).Nodup)
    (mem : i ∈ xs.flatMap fun a => [a.1,a.2]) :
    ∃ j, i ≠ j ∧ otherEnd xs i = some j ∧ otherEnd xs j = some i ∧ j ∈ xs.flatMap fun a => [a.1,a.2] := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨u,v⟩ := a
    change (u :: v :: xs.flatMap fun a => [a.1,a.2]).Nodup at nd
    change i ∈ u :: v :: xs.flatMap fun a => [a.1,a.2] at mem
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    by_cases h : u = i
    · subst i; exact ⟨v,nd.1.1,by simp [otherEnd,List.findSome?],by simp [otherEnd,List.findSome?,nd.1.1],by simp⟩
    by_cases e : v = i
    · subst i; exact ⟨u,Ne.symm h,by simp [otherEnd,List.findSome?,h],by simp [otherEnd,List.findSome?],by simp⟩
    obtain ⟨j,ne,left,right,hj⟩ := ih nd.2.2 (by simpa [Ne.symm h,Ne.symm e] using mem)
    have uj : u ≠ j := by rintro rfl; exact nd.1.2 hj
    have vj : v ≠ j := by rintro rfl; exact nd.2.1 hj
    exact ⟨j,ne,by simpa [otherEnd,List.findSome?,h,e] using left,
      by simpa [otherEnd,List.findSome?,uj,vj] using right,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)⟩

theorem mate (hp : ∀ v, IsPairing (pp v)) (p : G.Port) :
    partner pp p ≠ p ∧ partner pp (partner pp p) = p := by
  obtain ⟨v,i⟩ := p
  obtain ⟨j,ne,h,k,_⟩ := both (pp v) i ((hp v).nodup_iff.mpr (List.nodup_finRange _))
    ((hp v).mem_iff.mpr (List.mem_finRange i))
  have first : partner pp ⟨v,i⟩ = ⟨v,j⟩ := by simp [partner,h]
  rw [first]; exact ⟨by simp [Ne.symm ne],by simp [partner,k]⟩

def walk (pp : ∀ v, Pairs (G.deg v)) (y : G.Port) := G.link (partner pp y)

private theorem back (hp : ∀ v, IsPairing (pp v)) (y : G.Port) :
    walk pp (G.link (walk pp y)) = G.link y := by
  unfold walk; rw [G.link_involutive,(mate hp y).2]

/-- A path back to its own starting port would have a fixed port of either
the link or the internal pairing at its middle. -/
theorem distinct (hp : ∀ v, IsPairing (pp v)) (n : ℕ) (p : G.Port) :
    (walk pp)^[n] (G.link p) ≠ p := by
  match n with
  | 0 => exact G.link_ne p
  | 1 =>
    intro eq; change G.link (partner pp (G.link p)) = p at eq
    exact (mate hp (G.link p)).1 ((G.link_involutive _).symm.trans (congrArg G.link eq))
  | n+2 =>
    intro eq; rw [iterate_succ_apply,iterate_succ_apply'] at eq
    have rev := back hp ((walk pp)^[n] (walk pp (G.link p)))
    rw [eq] at rev
    exact distinct hp n (partner pp (G.link p)) (G.link_involutive.injective rev.symm)
termination_by n

private theorem rev (hp : ∀ v, IsPairing (pp v)) (n : ℕ) (x : G.Port) :
    (walk pp)^[n] (G.link ((walk pp)^[n] x)) = G.link x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply (walk pp) n,iterate_succ_apply' (walk pp) n x,back hp,ih]

private theorem stop {nr : G.V → Bool} {n k : ℕ} {y : G.Port} (lt : k < n)
    (last : nr ((walk pp)^[k] y).1 = true) (earlier : ∀ i < k, nr ((walk pp)^[i] y).1 = false) :
    (trailAux nr pp n y).2 = some ((walk pp)^[k] y) := by
  induction k generalizing n y with
  | zero => cases n with
    | zero => omega
    | succ n => simp [trailAux,show nr y.1 = true from last]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h : nr y.1 = false := earlier 0 (by omega)
      rw [trailAux,if_neg (by simp [h]),iterate_succ_apply]
      apply ih (by omega)
      · rwa [iterate_succ_apply] at last
      · intro i hi; exact earlier (i+1) (by omega)

theorem successor (hp : ∀ v, IsPairing (pp v)) (p : G.Port) (start : NonRelay G ids r p.1) :
    ∃ q, succPort ids r pp p = some q ∧ NonRelay G ids r q.1 ∧ q ≠ p ∧ succPort ids r pp q = some p := by
  classical
  let f := walk pp
  let y := G.link p
  let nr := fun v => decide (NonRelay G ids r v)
  have inj : Injective f := G.link_involutive.injective.comp (show Involutive (partner pp) from fun z => (mate hp z).2).injective
  have hit : ∃ k, k < Fintype.card G.Port ∧ nr (f^[k] y).1 = true := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (minimalPeriod_pos_of_mem_periodicPts (inj.mem_periodicPts y)).ne'
    have eq := isPeriodicPt_minimalPeriod f y
    change f^[minimalPeriod f y] y = y at eq
    rw [hk,iterate_succ_apply'] at eq
    have last : partner pp (f^[k] y) = p := G.link_involutive.injective eq
    have v : (f^[k] y).1 = p.1 := by
      have h := congrArg Sigma.fst last
      unfold partner at h; split at h <;> exact h
    have bound : minimalPeriod f y ≤ Fintype.card G.Port := minimalPeriod_le_card
    exact ⟨k,by omega,by rw [v]; exact decide_eq_true start⟩
  let k := Nat.find hit
  obtain ⟨lt,last⟩ := Nat.find_spec hit
  have early (i) (hi : i < k) : nr (f^[i] y).1 = false :=
    Bool.eq_false_iff.mpr fun e => Nat.find_min hit hi ⟨lt_trans hi lt,e⟩
  let q := f^[k] y
  have endpt : f^[k] (G.link q) = p := (rev hp k y).trans (G.link_involutive p)
  refine ⟨q,stop (nr := nr) (pp := pp) (y := y) lt last early,of_decide_eq_true last,distinct hp k p,?_⟩
  have old (i) (hi : i < k) : nr (f^[i] (G.link q)).1 = false := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi
    have cut : q = f^[i] (f (f^[j] y)) := by
      change f^[k] y = _; rw [hj,iterate_add_apply,iterate_succ_apply]
    rw [cut,show f^[i] (G.link (f^[i] (f (f^[j] y)))) = G.link (f (f^[j] y)) from rev hp i _]
    have step : G.link (f (f^[j] y)) = partner pp (f^[j] y) := G.link_involutive _
    rw [step]; unfold partner; split <;> exact early j (by omega)
  have ret : nr (f^[k] (G.link q)).1 = true := by rw [endpt]; exact decide_eq_true start
  exact (stop (pp := pp) (nr := nr) (k := k) (y := G.link q) lt ret old).trans (congrArg some endpt)

end EulerianLE.TrailMate

namespace EulerianLE.ProbeMap
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {pp : ∀ v, Pairs (G.deg v)} {u : G.V}

structure Describes (ids : G.V → ℕ) (r : ℕ) (pp : ∀ v, Pairs (G.deg v)) (u : G.V) (m : Fin (G.deg u) → Fin (G.deg u)) : Prop where
  inv : Function.Involutive m
  fixed : ∀ i, m i = i ↔ SuccCounting ids r pp ⟨u,i⟩
  edge : ∀ i j, succPort ids r pp ⟨u,i⟩ = some ⟨u,j⟩ ↔ m i = j ∧ i ≠ j

theorem existsMap (hp : ∀ v, IsPairing (pp v)) (hid : Function.Injective ids) (hu : ids u + 1 = r) :
    ∃ m, Describes ids r pp u m := by
  have choice (i : Fin (G.deg u)) : ∃ j : Fin (G.deg u),
      (i = j ∧ SuccCounting ids r pp ⟨u,i⟩) ∨
      (i ≠ j ∧ succPort ids r pp ⟨u,i⟩ = some ⟨u,j⟩ ∧ succPort ids r pp ⟨u,j⟩ = some ⟨u,i⟩) := by
    obtain ⟨⟨v,j⟩,hit,last,ne,back⟩ := TrailMate.successor (ids := ids) (r := r) hp (⟨u,i⟩ : G.Port) hu.ge
    change r ≤ ids v + 1 at last
    by_cases h : r ≤ ids v
    · exact ⟨i,Or.inl ⟨rfl,_,hit,h⟩⟩
    have eq : v = u := hid (by omega); subst v
    exact ⟨j,Or.inr ⟨by rintro rfl; contradiction,hit,back⟩⟩
  choose m hm using choice
  have noCount (i j : Fin (G.deg u)) (hit : succPort ids r pp ⟨u,i⟩ = some ⟨u,j⟩) : ¬ SuccCounting ids r pp ⟨u,i⟩ := by
    rintro ⟨q,hq,le⟩; rw [hit] at hq; cases hq; change r ≤ ids u at le; omega
  have edge (i j) : succPort ids r pp ⟨u,i⟩ = some ⟨u,j⟩ ↔ m i = j ∧ i ≠ j := by
    rcases hm i with ⟨self,c⟩ | ⟨ne,hit,_⟩
    · exact ⟨fun h => (noCount i j h c).elim,fun h => (h.2 (self.trans h.1)).elim⟩
    · constructor
      · intro h; rw [hit] at h; have eq : m i = j := by simpa using h
        exact ⟨eq,eq ▸ ne⟩
      · rintro ⟨rfl,_⟩; exact hit
  refine ⟨m,?_,?_,edge⟩
  · intro i; rcases hm i with ⟨self,_⟩ | ⟨_,_,back⟩
    · exact (congrArg m self.symm).trans self.symm
    · exact ((edge _ _).mp back).1
  · intro i; rcases hm i with ⟨self,c⟩|⟨ne,hit,_⟩
    · exact iff_of_true self.symm c
    · exact iff_of_false (Ne.symm ne) (noCount _ _ hit)

end EulerianLE.ProbeMap

namespace EulerianLE.CheckProbe
variable {d : ℕ}

def ends (W : Pairs d) := W.flatMap fun a => [a.1,a.2]

/-- At a probe-loop boundary the arcs form a partial matching on exactly the
non-counting ports. Their directions record which ports have sent or received. -/
structure Ledger (s : Store d) (σ ρ : Fin d → ℕ) : Prop where
  balanced : ∑ p, σ p = ∑ p, ρ p
  disjoint : (ends s.W).Nodup
  classified : ∀ p, p ∈ ends s.W ↔ s.pcls p = .nonCounting
  sent : ∀ p, σ p = if s.pcls p = .counting ∨ p ∈ s.W.map Prod.fst then 2 else 0
  consumed : ∀ p, ρ p = if s.pcls p = .counting ∨ p ∈ s.W.map Prod.snd then 2 else 0

theorem initial (x : ChunkIO d) : Ledger (Store.fresh x) (fun _ => 0) (fun _ => 0) := by
  constructor <;> simp [Store.fresh,ends]

private theorem inEnds {s : Store d} {p : Fin d} : p ∈ ends s.W ↔ p ∈ s.W.map Prod.fst ∨ p ∈ s.W.map Prod.snd := by
  simp only [ends,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,List.mem_map]
  constructor
  · rintro ⟨a,ha,h|h⟩; exact Or.inl ⟨a,ha,h.symm⟩; exact Or.inr ⟨a,ha,h.symm⟩
  · rintro (⟨a,ha,h⟩|⟨a,ha,h⟩); exact ⟨a,ha,Or.inl h.symm⟩; exact ⟨a,ha,Or.inr h.symm⟩

private theorem freshPort {s : Store d} {σ ρ} (l : Ledger s σ ρ) {p} (hp : s.pcls p = .unclassified) :
    p ∉ ends s.W ∧ p ∉ s.W.map Prod.fst ∧ p ∉ s.W.map Prod.snd ∧ σ p = 0 ∧ ρ p = 0 := by
  have h : p ∉ ends s.W := by rw [l.classified,hp]; decide
  have ⟨a,b⟩ := not_or.mp (mt inEnds.mpr h)
  exact ⟨h,a,b,by simp [l.sent,hp,a],by simp [l.consumed,hp,b]⟩

/-- The store update after the two sends on `i` and two receives on `j`.
The probed flag was set before the sends in `probeIter`. -/
def mark (s : Store d) (i j : Fin d) : Store d :=
  let t := {s with probed := Function.update s.probed i true}
  if j=i then {t with pcls := Function.update t.pcls i .counting} else
    {t with pcls := Function.update (Function.update t.pcls i .nonCounting) j .nonCounting, W := t.W ++ [(i,j)]}

theorem advance {s : Store d} {σ ρ} (l : Ledger s σ ρ) (i j : Fin d)
    (hi : s.pcls i = .unclassified) (hj : s.pcls j = .unclassified) :
    Ledger (mark s i j) (Function.update σ i (σ i+2)) (Function.update ρ j (ρ j+2)) := by
  obtain ⟨ni,fi,ti,si,ri⟩ := freshPort l hi; obtain ⟨nj,fj,tj,sj,rj⟩ := freshPort l hj
  have balance : ∑ p, Function.update σ i (σ i+2) p = ∑ p, Function.update ρ j (ρ j+2) p := by
    have a : ∀ (f : Fin d → ℕ) (q : Fin d), ∑ p, Function.update f q (f q+2) p = (∑ p, f p)+2 := by
      intro f q; rw [Finset.sum_update_of_mem (Finset.mem_univ q),← Finset.sum_erase_add _ f (Finset.mem_univ q),Finset.sdiff_singleton_eq_erase]; omega
    rw [a,a,l.balanced]
  by_cases eq : j=i
  · subst j; constructor
    · exact balance
    · exact (by simpa [mark] using l.disjoint)
    · intro p; by_cases h : p=i <;> simp_all [mark,Function.update,l.classified]
    · intro p; by_cases h : p=i <;> simp_all [mark,Function.update,l.sent]
    · intro p; by_cases h : p=i <;> simp_all [mark,Function.update,l.consumed]
  · constructor
    · exact balance
    · have add : ends ((s.W) ++ [(i,j)]) = ends s.W ++ [i,j] := by simp [ends]
      change (ends (mark s i j).W).Nodup; simp only [mark,eq,↓reduceIte,add]
      apply List.nodup_append.mpr; refine ⟨l.disjoint,by simp [Ne.symm eq],?_⟩
      intro a ha b hb; intro eq'; subst b; simp only [List.mem_cons,List.not_mem_nil,or_false] at hb; rcases hb with rfl|rfl; exact ni ha; exact nj ha
    · intro p; have add : ends (mark s i j).W = ends s.W ++ [i,j] := by simp [mark,eq,ends]
      rw [add]; by_cases a : p=i <;> by_cases b : p=j <;> simp_all [mark,Function.update,l.classified]
    · intro p; by_cases a : p=i <;> by_cases b : p=j <;> simp_all [mark,Function.update,l.sent]
    · intro p; by_cases a : p=i <;> by_cases b : p=j <;> simp_all [mark,Function.update,l.consumed]

theorem decreases (s : Store d) (i j : Fin d) (hi : s.pcls i = .unclassified) :
    (unclassifiedSet (mark s i j)).card < (unclassifiedSet s).card := by
  apply Finset.card_lt_card
  have sub : unclassifiedSet (mark s i j) ⊆ unclassifiedSet s := by
    intro p h; by_cases a : p=i <;> by_cases b : p=j <;> by_cases c : j=i <;> simp_all [mark,unclassifiedSet,Function.update]
  apply (Finset.ssubset_iff_of_subset sub).mpr
  exact ⟨i,by simp [unclassifiedSet,hi],by by_cases h : j=i <;> simp [mark,unclassifiedSet,h,Function.update,Ne.symm]⟩

theorem atMostTwo {s : Store d} {σ ρ} (l : Ledger s σ ρ) (p) : σ p ≤ 2 ∧ ρ p ≤ 2 := by simp [l.sent,l.consumed]; split_ifs <;> decide

private theorem separated (W : Pairs d) (nd : (ends W).Nodup) : ∀ p ∈ W.map Prod.fst, p ∉ W.map Prod.snd := by
  induction W with
  | nil => simp
  | cons a W ih =>
    change (a.1::a.2::ends W).Nodup at nd; simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    intro p p1 p2; simp only [List.map_cons,List.mem_cons] at p1 p2
    rcases p1 with rfl|p1 <;> rcases p2 with e|p2
    · exact nd.1.1 e
    · exact nd.1.2 ((inEnds (s := {Store.fresh (.none,[]) with W := W})).mpr (Or.inr p2))
    · subst p; exact nd.2.1 ((inEnds (s := {Store.fresh (.none,[]) with W := W})).mpr (Or.inl p1))
    · exact ih nd.2.2 _ p1 p2

theorem twoUsed {s : Store d} {σ ρ} (l : Ledger s σ ρ) (finished : firstUnclassified s = none) (localLeader : anyCounting s = false) :
    ∀ p, σ p + ρ p = 2 := by
  intro p; have nu := List.find?_eq_none.mp finished p (List.mem_finRange p)
  have nc : s.pcls p ≠ .counting := by have a := List.any_eq_false.mp localLeader p (List.mem_finRange p); simpa using a
  have act : s.pcls p = .nonCounting := by cases h : s.pcls p <;> simp_all
  obtain first|second := inEnds.mp ((l.classified p).mpr act)
  · have notBoth := separated _ l.disjoint _ first; simp [l.sent,l.consumed,nc,first,notBoth]
  · have notBoth : p ∉ s.W.map Prod.fst := fun h => separated _ l.disjoint _ h second; simp [l.sent,l.consumed,nc,second,notBoth]

end EulerianLE.CheckProbe

namespace EulerianLE.ProbeMark
open CheckProbe
variable {d : ℕ} {m : Fin d → Fin d} {s : Store d}

/-- A fixed point denotes a Counting neighbor. All other ports come in
pairs joined by relay paths back to the Check node. -/
structure Correct (m : Fin d → Fin d) (s : Store d) : Prop where
  fresh : ∀ p, s.pcls p = .unclassified → s.probed p = false ∧ s.pcls (m p) = .unclassified
  known : ∀ p, s.pcls p ≠ .unclassified →
    (s.pcls p = .counting ↔ m p = p) ∧ (m p = p → s.probed p = true) ∧
    (m p ≠ p → s.probed p ≠ s.probed (m p))
  arcs : ∀ p q, (p,q) ∈ s.W ↔ m p = q ∧ s.probed p = true ∧ s.probed q = false

theorem start (m : Fin d → Fin d) (x : ChunkIO d) : Correct m (Store.fresh x) := by
  constructor <;> simp [Store.fresh]

theorem step (inv : Function.Involutive m) (ok : Correct m s) (i : Fin d) (hi : s.pcls i = .unclassified) :
    Correct m (mark s i (m i)) := by
  obtain ⟨pi,hj⟩ := ok.fresh i hi
  have pj := (ok.fresh _ hj).1
  have rev (p : Fin d) : m p = i ↔ p = m i := by
    constructor
    · intro h; exact (inv p).symm.trans (congrArg m h)
    · rintro rfl; exact inv i
  have fwd (p : Fin d) : m p = m i ↔ p = i := inv.injective.eq_iff
  by_cases self : m i = i
  · simp only [mark,if_pos self]
    have away (p : Fin d) (h : p ≠ i) : m p ≠ i := fun e => h (((rev p).mp e).trans self)
    constructor
    · intro p hp; by_cases eq : p = i
      · simp [eq] at hp
      · simp [eq] at hp; simpa [eq,away p eq] using ok.fresh p hp
    · intro p hp; by_cases eq : p = i
      · subst p; simp [self]
      · simp [eq] at hp; simpa [eq,away p eq] using ok.known p hp
    · intro p q; rw [ok.arcs]
      by_cases eq : p=i
      · subst p; by_cases h : q=i
        · subst q; simp [self,pi]
        · simp [pi,self,h,Ne.symm h]
      · by_cases h : q=i
        · subst q; simp [away p eq]
        · simp [eq,h]
  · simp only [mark,if_neg self]
    constructor
    · intro p hp
      by_cases e : p=i
      · simp [e,Ne.symm self] at hp
      by_cases f : p=m i
      · simp [f] at hp
      have u : m p ≠ i := mt (rev p).mp f
      have v : m p ≠ m i := mt (fwd p).mp e
      simp [e,f] at hp; simpa [e,f,u,v] using ok.fresh p hp
    · intro p hp
      by_cases e : p=i
      · subst p; simp [Ne.symm self,self,pj]
      by_cases f : p=m i
      · subst p; simp [inv i,Ne.symm self,self,pj]
      have u : m p ≠ i := mt (rev p).mp f
      simp [e,f] at hp; simpa [e,f,u] using ok.known p hp
    · intro p q; simp only [List.mem_append,List.mem_singleton,Prod.mk.injEq,ok.arcs]
      by_cases e : p=i
      · subst p; by_cases h : q=m i
        · subst q; simp [self,pj]
        · simp [pi,Ne.symm h,h]
      · by_cases h : q=i
        · subst q; by_cases f : p=m i
          · subst p; simp [pj,self]
          · have u : m p ≠ i := mt (rev p).mp f; simp [u,e]
        · simp [e,h]

theorem nodup {σ ρ} (ledger : Ledger s σ ρ) : s.W.Nodup := by
  have aux (xs : Pairs d) (nd : (ends xs).Nodup) : xs.Nodup := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      change (a.1 :: a.2 :: ends xs).Nodup at nd
      obtain ⟨no,_,tl⟩ := (show a.1 ∉ a.2 :: ends xs ∧ a.2 ∉ ends xs ∧ (ends xs).Nodup by simpa only [List.nodup_cons] using nd)
      exact List.nodup_cons.mpr ⟨fun h => no (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a,h,by simp⟩)),ih tl⟩
  exact aux _ ledger.disjoint

end EulerianLE.ProbeMark

namespace EulerianLE.CounterResponse
open ChunkParallel PairEvaluation
variable {d : ℕ}

private abbrev C := Code d (Store d)
private abbrev Stk (d : ℕ) := List (Frame d (Store d))
private inductive Line | send₀ | wait₁ | take₁ | send₁ | wait₂ | take₂ | done | exit
private def stk (i : Fin d) : Line → Stk d
  | .send₀ => [.code (.send i (.recv i 1 (.send i (.recv i 1 .done))))]
  | .wait₁ => [.code (.recv i 1 (.send i (.recv i 1 .done)))]
  | .take₁ => [.code (takeN i 1 (.send i (.recv i 1 .done)))]
  | .send₁ => [.code (.send i (.recv i 1 .done))]
  | .wait₂ => [.code (.recv i 1 .done)]
  | .take₂ => [.code (takeN i 1 .done)]
  | .done => [.code .done]
  | .exit => []
private def ns : Line → ℕ
  | .send₀ => 0
  | .wait₁ | .take₁ | .send₁ => 1
  | _ => 2
private def nc : Line → ℕ
  | .send₀ | .wait₁ | .take₁ => 0
  | .send₁ | .wait₂ | .take₂ => 1
  | _ => 2
private def no : Line → ℕ
  | .send₀ | .wait₁ => 0
  | .take₁ | .send₁ | .wait₂ => 1
  | _ => 2

private structure Tracks (bs : List (Stk d)) (ls : Fin d → Line) : Prop where
  len : bs.length = d
  pos : ∀ i : Fin d, bs[i.val]? = some (stk i (ls i))

private theorem replace {bs : List (Stk d)} {ls} (h : Tracks bs ls) (i : Fin d) (l : Line) :
    Tracks (bs.set i.val (stk i l)) (Function.update ls i l) := by
  refine ⟨by simpa using h.len,?_⟩; intro j
  by_cases h' : j = i
  · subst j; simp [h.len,i.isLt]
  · have hv : j.val ≠ i.val := fun eq => h' (Fin.ext eq)
    simp [Ne.symm hv,Function.update_of_ne h',h.pos]

private theorem picked {bs : List (Stk d)} {ls} (h : Tracks bs ls) {ctx j b} (pick : Pick ctx bs j b) :
    ∃ i : Fin d, j = i.val ∧ bstep ctx (stk i (ls i)) = b := by
  obtain ⟨st,hs,hb⟩ := pick
  have idx : j < d := by by_contra! h'; rw [List.getElem?_eq_none (by simpa [h.len] using h')] at hs; contradiction
  let i : Fin d := ⟨j,idx⟩
  exact ⟨i,rfl,by rw [show stk i (ls i) = st from Option.some.inj ((h.pos i).symm.trans hs)]; exact hb⟩

private abbrev Prog (x : ChunkIO d) := chunkProg d .counting x
private def Counters {x : ChunkIO d} (c : LConfig (Prog x)) (ls : Fin d → Line) :=
  ∀ i, c.sent i = ns (ls i) ∧ c.consumed i = nc (ls i) ∧ c.obs i = no (ls i)

private theorem ctSend {x : ChunkIO d} (c : LConfig (Prog x)) {ls : Fin d → Line}
    (ct : Counters c ls) (i : Fin d) (l : Line)
    (hh : ns l = ns (ls i) + 1 ∧ nc l = nc (ls i) ∧ no l = no (ls i)) (st : (Prog x).State) :
    Counters (x := x) {c with status := .running st, sent := Function.update c.sent i (c.sent i+1)} (Function.update ls i l) := by
  intro j; specialize ct j; by_cases he : j = i
  · subst j; simp [hh.1,hh.2.1,hh.2.2,ct]
  · simpa [Function.update,he] using ct

private theorem ctTest {x : ChunkIO d} (c : LConfig (Prog x)) {ls : Fin d → Line}
    (ct : Counters c ls) (i : Fin d) (l : Line) (g : Guard d) (p : Fin d) (st : (Prog x).State) (sel : p ∈ g.ports)
    (same : g.ports = {i}) (need : g.need = 1)
    (hh : ns l = ns (ls i) ∧ nc l = nc (ls i) + (if g.take then 1 else 0) ∧ no l = max (no (ls i)) (nc (ls i)+1)) :
    let c' : LConfig (Prog x) := {c with status := .running st, obs := Function.update c.obs p (max (c.obs p) (c.consumed p + max g.need 1))}
    Counters (if g.take then {c' with queue := Function.update c.queue p (c.queue p-1), consumed := Function.update c.consumed p (c.consumed p+1)} else c') (Function.update ls i l) := by
  have he : p = i := by simpa [same] using sel
  subst p; dsimp only; intro j; specialize ct j; by_cases he : j = i
  · subst j; cases ht : g.take <;> simp_all [Function.update]
  · cases ht : g.take <;> simpa [Function.update,he,ht] using ct

private def fork (d : ℕ) : C (d := d) := .par ((List.finRange d).map fun i => .send i (.recv i 1 (.send i (.recv i 1 .done)))) .done

private inductive Shape (x : ChunkIO d) : LConfig (Prog x) → Prop where
  | asleep (c) (hs : c.status = .asleep) (ct : Counters c (fun _ => .send₀)) : Shape x c
  | start (c) (hs : c.status = .running (Prog x).init) (ct : Counters c (fun _ => .send₀)) : Shape x c
  | reset (c) (ctx) (hs : c.status = .running ⟨ctx,[.code (.resetCounters (fork d))],none⟩) (ct : Counters c (fun _ => .send₀)) : Shape x c
  | spawn (c) (ctx) (hs : c.status = .running ⟨ctx,[.code (fork d)],none⟩) (ct : Counters c (fun _ => .send₀)) : Shape x c
  | par (c) (ctx bs ls) (hs : c.status = .running ⟨ctx,[.code .done],some bs⟩) (tr : Tracks bs ls) (ct : Counters c ls) : Shape x c
  | join (c) (ctx) (hs : c.status = .running ⟨ctx,[.code .done],none⟩) (ct : Counters c (fun _ => .exit)) : Shape x c
  | finish (c) (ctx) (hs : c.status = .running ⟨ctx,[],none⟩) (ct : Counters c (fun _ => .exit)) : Shape x c
  | completed (c) (o) (hs : c.status = .completed o) (ct : Counters c (fun _ => .exit)) : Shape x c

private def weight : Line → ℕ
  | .send₀ => 7 | .wait₁ => 6 | .take₁ => 5 | .send₁ => 4 | .wait₂ => 3 | .take₂ => 2 | .done => 1 | .exit => 0
private def remaining (ls : Fin d → Line) := ∑ i, weight (ls i)
private theorem decrease (ls : Fin d → Line) (i : Fin d) (l') (h : weight l' < weight (ls i)) :
    remaining (Function.update ls i l') < remaining ls := by
  apply Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, by simpa using h⟩
  by_cases he : j = i
  · subst j; simpa using h.le
  · simp [Function.update,he]

private inductive After (x : ChunkIO d) (n : ℕ) (z : LConfig (Prog x)) : Prop where
  | joined (ctx) (hs : z.status = .running ⟨ctx,[.code .done],none⟩) (ct : Counters z (fun _ => .exit))
  | parallel (ctx bs ls) (hs : z.status = .running ⟨ctx,[.code .done],some bs⟩) (tr : Tracks bs ls)
      (lt : remaining ls < n) (ct : Counters z ls)

private theorem sendLine (ctx : Ctx d (Store d)) (i : Fin d) (l : Line) {p c' s}
    (h : bstep ctx (stk i l) = .send p c' s) :
    p = i ∧ ∃ l', s = stk i l' ∧ weight l' < weight l ∧ ns l' = ns l + 1 ∧ nc l' = nc l ∧ no l' = no l := by
  cases l <;> simp [bstep,stk,BStep.sendAt,takeN] at h
  all_goals obtain ⟨rfl,rfl,rfl⟩ := h
  · exact ⟨rfl,.wait₁,rfl,by decide,rfl,rfl,rfl⟩
  · exact ⟨rfl,.wait₂,rfl,by decide,rfl,rfl,rfl⟩

private theorem testLine (ctx : Ctx d (Store d)) (i : Fin d) (l : Line) {g f}
    (h : bstep ctx (stk i l) = .block g f) :
    g.ports = {i} ∧ g.need = 1 ∧ ∃ l', (f i).2 = stk i l' ∧ weight l' < weight l ∧ ns l' = ns l ∧
      nc l' = nc l + (if g.take then 1 else 0) ∧ no l' = max (no l) (nc l+1) := by
  cases l <;> simp [bstep,stk,BStep.sendAt,takeN] at h
  all_goals obtain ⟨rfl,rfl⟩ := h
  · exact ⟨rfl,rfl,.take₁,rfl,by decide,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,.send₁,rfl,by decide,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,.take₂,rfl,by decide,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,.done,rfl,by decide,rfl,rfl,rfl⟩

private theorem parStep {x : ChunkIO d} {c z : LConfig (Prog x)} {ctx bs ls}
    (hs : c.status = .running ⟨ctx,[.code .done],some bs⟩) (tr : Tracks bs ls) (ct : Counters c ls)
    (step : c.opStep = some z) : After x (remaining ls) z := by
  let st : (Prog x).State := ⟨ctx,[.code .done],some bs⟩
  let out := fun (v : Ctx d (Store d)) => (v.store.result,v.store.pi)
  have instr : Dispatch ctx [.code .done] bs out ((Prog x).step st) := dispatch ..
  change c.status = .running st at hs
  simp only [LConfig.opStep,hs] at step
  generalize hi : (Prog x).step st = ins at instr step
  cases instr with
  | join hempty =>
    simp only [Option.some.injEq] at step; subst z; apply After.joined _ rfl
    intro i; have he := hempty _ (List.mem_of_getElem? (tr.pos i)); specialize ct i
    cases hh : ls i <;> simp [hh,stk] at he; simpa [hh] using ct
  | halt j hp =>
    obtain ⟨i,_,hh⟩ := picked tr hp; cases hl : ls i <;> simp [hl,stk,bstep,takeN,BStep.sendAt] at hh
  | tau j c' s hp =>
    obtain ⟨i,rfl,hh⟩ := picked tr hp
    cases hl : ls i <;> simp [hl,stk,bstep,takeN,BStep.sendAt] at hh
    obtain ⟨rfl,rfl⟩ := hh
    simp only [Option.some.injEq] at step; subst z
    apply After.parallel _ _ _ rfl (replace tr i .exit) (decrease ls i _ (by rw [hl]; decide))
    intro a; specialize ct a; by_cases eq : a = i
    · subst a; simpa [Function.update,hl,ns,nc,no] using ct
    · simpa [Function.update,eq] using ct
  | send j p c' s hp =>
    obtain ⟨i,rfl,hh⟩ := picked tr hp; obtain ⟨rfl,l',rfl,lt,hn⟩ := sendLine _ _ _ hh
    simp only [Option.some.injEq] at step; subst z
    exact After.parallel _ _ _ rfl (replace tr _ l') (decrease _ _ _ lt) (ctSend c ct _ l' hn _)
  | test gs sc _ success =>
    cases hf : fireFrom c.queue gs 0 with
    | none => simp [hf] at step
    | some v =>
      obtain ⟨n,g,p⟩ := v; obtain ⟨mem,j,f,hp,hsc⟩ := success _ _ _ _ hf
      obtain ⟨i,rfl,hh⟩ := picked tr hp; obtain ⟨ports,need,l',hs',lt,counts⟩ := testLine _ _ _ hh
      have eq : p = i := by simpa [ports] using mem
      subst p
      have next := ctTest c ct i l' g i (sc n i) mem ports need counts
      rw [hs'] at hsc
      cases ht : g.take <;> simp [hf,ht] at step <;> subst z <;>
        apply After.parallel _ _ _ (congrArg Status.running hsc) (replace tr _ l') (decrease _ _ _ lt) _
      all_goals first | exact replace tr _ l' | simpa [ht] using next

private theorem initialTracks : Tracks (((List.finRange d).map fun i => Code.send i (.recv i 1 (.send i (.recv i 1 .done)))).map (fun b => [Frame.code b])) (fun _ => .send₀) := by
  constructor
  · simp
  · intro i; simp [stk,i.isLt]

private theorem stable {x : ChunkIO d} {c z : LConfig (Prog x)} (inv : Shape x c) (h : LStep _ c z) : Shape x z := by
  cases h with
  | wake hw =>
    cases inv with
    | asleep _ ct => exact Shape.start _ rfl ct
    | _ => simp_all
  | deliver i _ =>
    cases inv with
    | asleep hs ct => exact Shape.asleep _ hs ct
    | start hs ct => exact Shape.start _ hs ct
    | reset ctx hs ct => exact Shape.reset _ ctx hs ct
    | spawn ctx hs ct => exact Shape.spawn _ ctx hs ct
    | par ctx bs ls hs tr ct => exact Shape.par _ ctx bs ls hs tr ct
    | join ctx hs ct => exact Shape.join _ ctx hs ct
    | finish ctx hs ct => exact Shape.finish _ ctx hs ct
    | completed o hs ct => exact Shape.completed _ o hs ct
  | op _ op =>
    cases inv with
    | asleep hs _ | completed _ hs _ => simp [LConfig.opStep,hs] at op
    | start hs ct =>
      simp only [LConfig.opStep,hs] at op
      change some _ = some z at op
      symm at op; cases Option.some.inj op; exact Shape.reset _ _ rfl ct
    | reset ctx hs ct =>
      simp only [LConfig.opStep,hs] at op; change some _ = some z at op
      symm at op; cases Option.some.inj op; exact Shape.spawn _ _ rfl ct
    | spawn ctx hs ct =>
      simp only [LConfig.opStep,hs] at op; change some _ = some z at op
      symm at op; cases Option.some.inj op; exact Shape.par _ _ _ _ rfl initialTracks ct
    | par _ _ _ hs tr ct =>
      cases parStep hs tr ct op with
      | joined ctx hs ct => exact Shape.join _ ctx hs ct
      | parallel ctx bs ls hs tr _ ct => exact Shape.par _ ctx bs ls hs tr ct
    | join _ hs ct =>
      simp only [LConfig.opStep,hs] at op; change some _ = some z at op
      symm at op; cases Option.some.inj op; exact Shape.finish _ _ rfl ct
    | finish _ hs ct =>
      simp only [LConfig.opStep,hs] at op; change some _ = some z at op
      symm at op; cases Option.some.inj op; exact Shape.completed _ _ rfl ct

/-- Counting can send a second pulse only after the first receive. At a
disabled, awake node the first delivery is already enough to force it. -/
structure Profile {P : NodeProg d (ChunkIO d)} (f : Hist P) : Prop where
  bounded : ∀ t i, (f t 0).sent i ≤ 2 ∧ ((f t 0).sent i = 2 → 0 < (f t 0).consumed i)
  answers : ∀ t, ∃ u, t ≤ u ∧ ∀ i, 0 < (f u 0).queue i + (f u 0).consumed i → (f u 0).sent i = 2

private theorem liveLine {x : ChunkIO d} {c : LConfig (Prog x)} {ctx bs ls}
    (hs : c.status = .running ⟨ctx,[.code .done],some bs⟩) (tr : Tracks bs ls) (ct : Counters c ls)
    (off : c.enabled = false) (i : Fin d) (input : 0 < c.queue i + c.consumed i) : c.sent i = 2 := by
  simp only [LConfig.enabled,hs] at off
  cases ins : (Prog x).step ⟨ctx,[.code .done],some bs⟩ <;> rw [ins] at off <;> try contradiction
  rename_i gs fl sc
  change RunState.step PairParallel.Out ⟨ctx,[.code .done],some bs⟩ = .test gs fl sc at ins
  obtain ⟨hsent,hcons,_⟩ := ct i
  by_contra fail
  have early : ls i = .send₀ ∨ ls i = .wait₁ ∨ ls i = .take₁ ∨ ls i = .send₁ := by
    cases l : ls i <;> simp_all [ns]
  have active : bstep ctx (stk i (ls i)) ≠ .finished := by
    rcases early with a|a|a|a <;> simp [a,stk,bstep,BStep.sendAt,takeN]
  obtain ⟨g,f,eq,hg⟩ := testCovers ins (show Pick ctx bs i.val (bstep ctx (stk i (ls i))) from ⟨_,tr.pos i,rfl⟩) active
  obtain ⟨ports,need,_⟩ := testLine _ _ _ eq
  have hq : 0 < c.queue i := by
    rcases early with a|a|a|a <;> simp [a,stk,bstep,BStep.sendAt,takeN,nc] at eq hcons <;> omega
  have hit := readyGuard g hg c.queue i (by simp [ports]) (by rw [need]; omega) 0
  cases e : fireFrom c.queue gs 0 with
  | none => contradiction
  | some _ => simp [e] at off

theorem profile {x : ChunkIO d} {P : NodeProg d (ChunkIO d)} {f : Hist P}
    (ex : Execution f) (kind : P = Prog x) : Profile f := by
  subst P
  have reached (t) : ∃ a, Shape x (f t a) := by
    induction t with
    | zero => refine ⟨fun _ => 0,?_⟩; rw [ex.init]; exact .asleep _ rfl (fun _ => ⟨rfl,rfl,rfl⟩)
    | succ t ih =>
      obtain ⟨a,h⟩ := ih; obtain ⟨b,e|step⟩ := ex.next t a
      · exact ⟨b,e.symm ▸ h⟩
      · exact ⟨b,stable h step⟩
  let good (t : ℕ) := ∀ i, 0 < (f t 0).queue i + (f t 0).consumed i → (f t 0).sent i = 2
  have finished (t a) (ct : Counters (x := x) (f t a) (fun _ => .exit)) : good t := by
    intro i _; rw [← (ex.vals t a).1]; exact (ct i).1
  have loop (m : ℕ) (t a ctx bs ls) (eq : remaining ls = m)
      (hs : (f t a).status = .running ⟨ctx,[.code .done],some bs⟩) (tr : Tracks bs ls) (ct : Counters (x := x) (f t a) ls) :
      ∃ u, t ≤ u ∧ good u := by
    induction m using Nat.strong_induction_on generalizing t a ctx bs ls with
    | h m ih =>
      cases en : (f t a).enabled with
      | false =>
        refine ⟨t,le_rfl,?_⟩; obtain ⟨s,r,q⟩ := ex.vals t a
        simpa only [good,s,r,q] using liveLine hs tr ct en
      | true =>
        obtain ⟨b,step⟩ := ex.go t a en
        cases parStep hs tr ct step with
        | joined _ _ ct' => exact ⟨t+1,by omega,finished _ _ ct'⟩
        | parallel ctx' bs' ls' hs' tr' lt ct' =>
          obtain ⟨u,le,h⟩ := ih (remaining ls') (by omega) (t+1) b ctx' bs' ls' rfl hs' tr' ct'
          exact ⟨u,by omega,h⟩
  have spawned (v a ctx) (hs : (f v a).status = .running ⟨ctx,[.code (fork d)],none⟩)
      (ct : Counters (x := x) (f v a) (fun _ => .send₀)) : ∃ u, v ≤ u ∧ good u := by
    obtain ⟨b,step⟩ := ex.go v a (by rw [LConfig.enabled,hs]; rfl)
    rw [LConfig.opStep,hs] at step; change some _ = some _ at step
    have eq := Option.some.inj step
    obtain ⟨u,vu,ok⟩ := loop _ (v+1) b ctx _ _ rfl (by rw [← eq]) initialTracks (by rw [← eq]; exact ct)
    exact ⟨u,by omega,ok⟩
  have reset (v a ctx) (hs : (f v a).status = .running ⟨ctx,[.code (.resetCounters (fork d))],none⟩)
      (ct : Counters (x := x) (f v a) (fun _ => .send₀)) : ∃ u, v ≤ u ∧ good u := by
    obtain ⟨b,step⟩ := ex.go v a (by rw [LConfig.enabled,hs]; rfl)
    rw [LConfig.opStep,hs] at step; change some _ = some _ at step
    have eq := Option.some.inj step
    have next : ∃ z, (f (v+1) b).status = .running ⟨z,[.code (fork d)],none⟩ := by rw [← eq]; exact ⟨_,rfl⟩
    obtain ⟨z,hz⟩ := next
    obtain ⟨u,vu,ok⟩ := spawned (v+1) b z hz (by rw [← eq]; exact ct)
    exact ⟨u,by omega,ok⟩
  constructor
  · intro t i; obtain ⟨a,h⟩ := reached t; obtain ⟨s,r,_⟩ := ex.vals t a; rw [← s,← r]
    cases h with
    | par _ _ ls _ _ ct =>
      obtain ⟨hs,hc,_⟩ := ct i; rw [hs,hc]
      cases ls i <;> decide
    | asleep _ ct | start _ ct | reset _ _ ct | spawn _ _ ct | join _ _ ct | finish _ _ ct | completed _ _ ct =>
      obtain ⟨hs,hc,_⟩ := ct i; rw [hs,hc]; simp [ns,nc]
  · intro t; obtain ⟨w,awake⟩ := ex.awake
    suffices ∀ v a, t ≤ v → (f v a).status ≠ .asleep → Shape x (f v a) → ∃ u, t ≤ u ∧ good u by
      obtain ⟨a,h⟩ := reached (max t w); exact this _ _ (le_max_left _ _) (awake _ (le_max_right _ _) _) h
    intro v a le hw h
    cases h with
    | asleep hs _ => contradiction
    | join _ _ ct | finish _ _ ct | completed _ _ ct => exact ⟨v,le,finished _ _ ct⟩
    | par ctx bs ls hs tr ct =>
      obtain ⟨u,vu,ok⟩ := loop _ v a ctx bs ls rfl hs tr ct; exact ⟨u,le.trans vu,ok⟩
    | spawn ctx hs ct =>
      obtain ⟨u,vu,ok⟩ := spawned v a ctx hs ct; exact ⟨u,le.trans vu,ok⟩
    | reset ctx hs ct =>
      obtain ⟨u,vu,ok⟩ := reset v a ctx hs ct; exact ⟨u,le.trans vu,ok⟩
    | start hs ct =>
      obtain ⟨b,step⟩ := ex.go v a (by rw [LConfig.enabled,hs]; rfl)
      rw [LConfig.opStep,hs] at step; change some _ = some _ at step
      have eq := Option.some.inj step
      have next : ∃ z, (f (v+1) b).status = .running ⟨z,[.code (.resetCounters (fork d))],none⟩ := by
        rw [← eq]; exact ⟨_,rfl⟩
      obtain ⟨z,hz⟩ := next
      obtain ⟨u,vu,ok⟩ := reset (v+1) b z hz (by rw [← eq]; exact ct)
      exact ⟨u,by omega,ok⟩

end EulerianLE.CounterResponse

namespace EulerianLE.ProbeSignal
open PairEvaluation CounterResponse ProbeMap LocalHistory
variable {d : ℕ} {P : NodeProg d (ChunkIO d)}

structure Signals (m : Fin d → Fin d) (f : Hist P) : Prop where
  grows : ∀ {t u}, t ≤ u → ∀ p, (f t 0).sent p ≤ (f u 0).sent p
  heard : ∀ t, (∀ p, (f t 0).sent p ≤ 2) → ∀ j,
    2 ≤ (f t 0).queue j + (f t 0).consumed j → 0 < (f t 0).sent (m j)
  reply : (∀ t p, (f t 0).sent p ≤ 2) → ∀ t i, (f t 0).sent i = 2 →
    ∃ u, t ≤ u ∧ 2 ≤ (f u 0).queue (m i) + (f u 0).consumed (m i)

variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _))

private theorem counts (fair : IsFair ρ) (hr : 1 ≤ r) (v : G.V) (hv : r ≤ ids v) :
    Profile (fun t a => view (ρ.cfg t) v a) := by
  have kind : chunkKind r (ids v) = .counting := by simp [chunkKind,hv,show r ≠ 0 by omega]
  apply profile (x := x v) (execution ρ fair v)
  change chunkProg (G.deg v) (chunkKind r (ids v)) (x v) = chunkProg _ .counting _
  rw [kind]

theorem signals (hG : G.IsEulerian) (hid : Function.Injective ids) (hr : 1 ≤ r) (hx : ValidConfig G ids r x)
    (fair : IsFair ρ) {u : G.V} (hu : ids u + 1 = r) {m} (desc : Describes ids r (pairsOf G x) u m) :
    Signals m (fun t a => view (ρ.cfg t) u a) := by
  have law (p : Fin (G.deg u)) := PairBridge.edgeLaw G hG ids hid r hr x hx ρ fair ⟨u,p⟩
  constructor
  · intro t w le p; exact QuietExit.sentMono ρ le ⟨u,p⟩
  · intro t limit j hear
    change 2 ≤ (ρ.cfg t).delivered ⟨u,j⟩ at hear
    change 0 < (ρ.cfg t).sent ⟨u,m j⟩
    by_cases fixed : m j = j
    · rw [fixed]
      obtain ⟨⟨v,i⟩,hit,count⟩ := (desc.fixed j).mp fixed
      have prof := counts ρ fair hr v count
      have bound : (ρ.cfg t).sent ⟨v,i⟩ ≤ 2 ∧ ((ρ.cfg t).sent ⟨v,i⟩ = 2 → 0 < (ρ.cfg t).consumed ⟨v,i⟩) := prof.bounded t i
      obtain ⟨_,there,back⟩ := (law j ⟨v,i⟩ hu.ge hit).1 t (limit j) bound.1
      have twice := le_antisymm bound.1 (hear.trans back)
      exact lt_of_lt_of_le (bound.2 twice) ((Nat.le_add_left _ _).trans there)
    · have hit := (desc.edge j (m j)).mpr ⟨rfl,Ne.symm fixed⟩
      have upper := ((law j ⟨u,m j⟩ hu.ge hit).1 t (limit j) (limit (m j))).2.2
      exact lt_of_lt_of_le (by decide : 0 < 2) (hear.trans upper)
  · intro limit t i sent
    change (ρ.cfg t).sent ⟨u,i⟩ = 2 at sent
    suffices ∃ w, 2 ≤ (ρ.cfg w).delivered ⟨u,m i⟩ by
      obtain ⟨w,h⟩ := this
      exact ⟨max t w,le_max_left _ _,h.trans (TrailWire.mono ρ _ (le_max_right _ _))⟩
    by_cases fixed : m i = i
    · rw [fixed]
      obtain ⟨⟨v,j⟩,hit,count⟩ := (desc.fixed i).mp fixed
      have prof := counts ρ fair hr v count
      have edge := (law i ⟨v,j⟩ hu.ge hit).2.1 fun w => ⟨limit w i,(prof.bounded w j).1⟩
      obtain ⟨w,arrived⟩ := edge.1 t
      rw [sent] at arrived
      obtain ⟨k,le,reply⟩ := prof.answers w
      have pos : 0 < (ρ.cfg k).delivered ⟨v,j⟩ := lt_of_lt_of_le (by decide : 0 < 2)
        (arrived.trans (TrailWire.mono ρ _ le))
      have out : (ρ.cfg k).sent ⟨v,j⟩ = 2 := reply j pos
      obtain ⟨z,hz⟩ := edge.2.1 k
      exact ⟨z,out.ge.trans hz⟩
    · have hit := (desc.edge i (m i)).mpr ⟨rfl,Ne.symm fixed⟩
      have edge := (law i ⟨u,m i⟩ hu.ge hit).2.1 fun w => ⟨limit w i,limit w (m i)⟩
      obtain ⟨w,hw⟩ := edge.1 t; exact ⟨w,sent.ge.trans hw⟩

end EulerianLE.ProbeSignal

namespace EulerianLE.ProbeClock
open PairEvaluation PairFrame
variable {d : ℕ} {x : ChunkIO d}
abbrev Prog (x : ChunkIO d) := chunkProg d .check x
abbrev PC (x : ChunkIO d) := Hist (Prog x)

structure Clock (f : PC x) : Prop extends Execution f where
  status : ∀ t a, (f t a).status = (f t 0).status

structure At (f : PC x) (t : ℕ) (c : Env d) (s : St d) : Prop where
  run : (f t 0).status = .running ⟨c,s,none⟩
  sent : (f t 0).sent = c.sig
  used : (f t 0).consumed = c.rho

variable {f : PC x} {t : ℕ} {c w : Env d} {s z : St d}

theorem tau (clk : Clock f) (atC : At f t c s)
    (ins : RunState.step PairParallel.Out ⟨c,s,none⟩ = .tau ⟨w,z,none⟩)
    (sig : w.sig = c.sig) (rho : w.rho = c.rho) : At f (t+1) w z := by
  change (Prog x).step ⟨c,s,none⟩ = .tau ⟨w,z,none⟩ at ins
  obtain ⟨b,step⟩ := clk.go t 0 (by simp [LConfig.enabled,atC.run,ins])
  simp only [LConfig.opStep,atC.run,ins,Option.some.injEq] at step
  obtain ⟨a,r,_⟩ := clk.vals (t+1) b
  constructor
  · rw [← clk.status _ b,← step]
  · rw [← a,← step]; exact atC.sent.trans sig.symm
  · rw [← r,← step]; exact atC.used.trans rho.symm

def sendCtx (c : Env d) (i : Fin d) : Env d := {c with sig := Function.update c.sig i (c.sig i+1)}
def takeCtx (c : Env d) (i : Fin d) : Env d := {c with rho := Function.update c.rho i (c.rho i+1)}

theorem send (clk : Clock f) {i k} (atC : At f t c (.code (.send i k)::s)) :
    At f (t+1) (sendCtx c i) (.code k::s) := by
  obtain ⟨b,step⟩ := clk.go t 0 (by rw [LConfig.enabled,atC.run]; rfl)
  rw [LConfig.opStep,atC.run] at step
  change some ({f t 0 with status := .running ⟨sendCtx c i,.code k::s,none⟩, sent := Function.update (f t 0).sent i ((f t 0).sent i+1)} : LConfig (Prog x)) = some (f (t+1) b) at step
  have eq := Option.some.inj step; obtain ⟨a,r,_⟩ := clk.vals (t+1) b
  constructor
  · rw [← clk.status _ b,← eq]
  · rw [← a,← eq]; simp [sendCtx,atC.sent]
  · rw [← r,← eq]; exact atC.used

private theorem one (i : Fin d) (n : ℕ) (b : Bool) (q : Fin d → ℕ) (pos : max n 1 ≤ q i) :
    (Guard.mk n {i} b).select q = some i := by
  unfold Guard.select
  cases h : (List.finRange d).find? (fun p => decide (p ∈ ({i} : Finset _)) && decide (max n 1 ≤ q p)) with
  | none => have no := List.find?_eq_none.mp h i (List.mem_finRange i); simp [pos] at no
  | some p => have ok := List.find?_some h; simp at ok; rw [ok.1]

theorem peek (clk : Clock f) (atC : At f t c s) {g : Guard d} {sc : ℕ → Fin d → RunState d (Store d)} {p}
    (ins : RunState.step PairParallel.Out ⟨c,s,none⟩ = .test [g] none sc)
    (sel : g.select (f t 0).queue = some p) (keep : g.take = false) (next : sc 0 p = ⟨c,z,none⟩) :
    At f (t+1) c z ∧ (f (t+1) 0).queue = (f t 0).queue := by
  change (Prog x).step ⟨c,s,none⟩ = .test [g] none sc at ins
  obtain ⟨b,step⟩ := clk.go t 0 (by simp [LConfig.enabled,atC.run,ins,fireFrom,sel])
  simp only [LConfig.opStep,atC.run,ins,fireFrom,sel,keep,Bool.false_eq_true,↓reduceIte,next,Option.some.injEq] at step
  obtain ⟨a,r,q⟩ := clk.vals (t+1) b
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [← clk.status _ b,← step]
  · rw [← a,← step]; exact atC.sent
  · rw [← r,← step]; exact atC.used
  · rw [← q,← step]

theorem take (clk : Clock f) {p k} (atC : At f t c (.code (.consumeAt {p} k)::s)) (pos : 1 ≤ (f t 0).queue p) :
    At f (t+1) (takeCtx c p) (.code (k p)::s) ∧ (f (t+1) 0).queue p = (f t 0).queue p - 1 := by
  let sc : ℕ → Fin d → RunState d (Store d) := fun _ i => ⟨takeCtx c i,.code (k i)::s,none⟩
  have ins : (Prog x).step ⟨c,.code (.consumeAt {p} k)::s,none⟩ = .test [⟨1,{p},true⟩] none sc := rfl
  have sel := one p 1 true (f t 0).queue pos
  obtain ⟨b,step⟩ := clk.go t 0 (by simp [LConfig.enabled,atC.run,ins,fireFrom,sel])
  simp only [LConfig.opStep,atC.run,ins,fireFrom,sel,↓reduceIte,Option.some.injEq] at step
  obtain ⟨a,r,q⟩ := clk.vals (t+1) b
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [← clk.status _ b,← step]
  · rw [← a,← step]; exact atC.sent
  · rw [← r,← step]; simp [takeCtx,atC.used]
  · rw [← q,← step]; simp

theorem receive (clk : Clock f) {p k} (atC : At f t c (.code (.recv p 2 k)::s)) (pos : 2 ≤ (f t 0).queue p) :
    At f (t+3) (takeCtx (takeCtx c p) p) (.code k::s) := by
  let sc : ℕ → Fin d → RunState d (Store d) := fun _ _ => ⟨c,.code (takeN p 2 k)::s,none⟩
  obtain ⟨a,q⟩ := peek clk atC (g := ⟨2,{p},false⟩) (sc := sc) (z := .code (takeN p 2 k)::s) rfl (one p 2 false _ pos) rfl rfl
  have h : 2 ≤ (f (t+1) 0).queue p := by rwa [q]
  obtain ⟨b,q'⟩ := take clk (k := fun _ => takeN p 1 k) a (by omega)
  exact (take clk (k := fun _ => k) b (by omega)).1

end EulerianLE.ProbeClock

namespace EulerianLE.ProbeClock
open PairFrame ProbeSignal CheckProbe ProbeMark
variable {d : ℕ} {x : ChunkIO d} {f : PC x} {t : ℕ} {c : Env d} {s : St d} {m : Fin d → Fin d}

theorem wake (clk : Clock f) : ∃ t, At f t (⟨Store.fresh x,fun _ => 0,fun _ => 0⟩ : Env d) [.code (chunkCode d .check)] := by
  classical
  obtain ⟨w,aw⟩ := clk.awake
  have awake : ∃ t, (f t 0).status ≠ .asleep := ⟨w,aw w le_rfl 0⟩
  let n := Nat.find awake
  have start : (f n 0).status ≠ .asleep := Nat.find_spec awake
  have prev (t) (h : t < n) : (f t 0).status = .asleep := not_not.mp (Nat.find_min awake h)
  have asleep (t) (h : t < n) : (f t 0).sent = 0 ∧ (f t 0).consumed = 0 := by
    induction t with
    | zero => rw [show (0 : Fin d → ℕ) = fun _ => 0 by rfl,clk.init]; exact ⟨rfl,rfl⟩
    | succ t ih =>
      obtain ⟨a,h⟩ := ih (by omega); obtain ⟨b,e⟩ := clk.next t 0; obtain ⟨bs,br,_⟩ := clk.vals (t+1) b
      rw [←bs,←br]; rcases e with same | step
      · rw [same]; exact ⟨a,h⟩
      · generalize eq : f (t+1) b = z at step ⊢
        cases step with
        | wake | deliver => exact ⟨a,h⟩
        | op _ op => simp [LConfig.opStep,prev t (by omega)] at op
  have pos : n ≠ 0 := by
    intro eq; rw [eq,show (0 : Fin d → ℕ) = fun _ => 0 by rfl,clk.init] at start; exact start rfl
  obtain ⟨t,eq⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have old := prev t (by omega); obtain ⟨a,h⟩ := asleep t (by omega)
  rw [eq] at start
  obtain ⟨b,e⟩ := clk.next t 0; obtain ⟨bs,br,_⟩ := clk.vals (t+1) b
  rw [←clk.status _ b] at start
  refine ⟨t+1,?_⟩
  suffices (f (t+1) b).status = .running (Prog x).init ∧ (f (t+1) b).sent = 0 ∧ (f (t+1) b).consumed = 0 by
    rw [clk.status,bs,br] at this; exact ⟨this.1,this.2.1,this.2.2⟩
  rcases e with same|step
  · rw [same] at start; contradiction
  · generalize f (t+1) b = z at start step ⊢
    cases step with
    | wake => exact ⟨rfl,a,h⟩
    | deliver => exact (start old).elim
    | op _ op => simp [LConfig.opStep,old] at op

private theorem frozen (clk : Clock f) {g : Guard d} {sc}
    (a : At f t c s) (ins : RunState.step PairParallel.Out ⟨c,s,none⟩ = .test [g] none sc)
    (blocked : g.select (f t 0).queue = Option.none) : At f (t+1) c s := by
  obtain ⟨b,e⟩ := clk.next t 0; obtain ⟨bs,br,_⟩ := clk.vals (t+1) b
  change (Prog x).step ⟨c,s,none⟩ = .test [g] none sc at ins
  suffices (f (t+1) b).status = (f t 0).status ∧ (f (t+1) b).sent = (f t 0).sent ∧ (f (t+1) b).consumed = (f t 0).consumed by
    rw [clk.status _ b,bs,br] at this; exact ⟨this.1.trans a.run,this.2.1.trans a.sent,this.2.2.trans a.used⟩
  rcases e with same|step
  · rw [same]; exact ⟨rfl,rfl,rfl⟩
  · generalize f (t+1) b = z at step ⊢
    cases step with
    | wake h => rw [a.run] at h; contradiction
    | deliver => exact ⟨rfl,rfl,rfl⟩
    | op _ op => simp [LConfig.opStep,a.run,ins,fireFrom,blocked] at op

theorem freshZero {store : Store d} {σ ρ} (l : Ledger store σ ρ) (p) (h : store.pcls p = .unclassified) :
    σ p = 0 ∧ ρ p = 0 := by
  have ne : p ∉ ends store.W := by rw [l.classified,h]; decide
  have noL : p ∉ store.W.map Prod.fst := by rintro u; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp u; exact ne (List.mem_flatMap.mpr ⟨a,ha,by simp⟩)
  have noR : p ∉ store.W.map Prod.snd := by rintro u; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp u; exact ne (List.mem_flatMap.mpr ⟨a,ha,by simp⟩)
  exact ⟨by simp [l.sent,h,noL],by simp [l.consumed,h,noR]⟩

theorem respond (clk : Clock f) (sig : Signals m f) (inv : Function.Involutive m)
    {base : Store d} {i : Fin d} {k : Fin d → Code d (Store d)} (ok : Correct m base)
    (hi : base.pcls i = .unclassified) (limit : ∀ p, c.sig p ≤ 2) (sent : c.sig i = 2)
    (fresh : ∀ p, base.pcls p = .unclassified → (p ≠ i → c.sig p = 0) ∧ c.rho p = 0)
    (start : At f t c (.code (.waitAt 2 (unclassifiedSet base) k)::s)) :
    ∃ u, At f u c (.code (k (m i))::s) ∧ 2 ≤ (f u 0).queue (m i) := by
  let g : Guard d := ⟨2,unclassifiedSet base,false⟩
  let xs := Frame.code (Code.waitAt 2 (unclassifiedSet base) k)::s
  let sc : ℕ → Fin d → RunState d (Store d) := fun _ p => ⟨c,.code (k p)::s,none⟩
  have ins : RunState.step PairParallel.Out ⟨c,xs,none⟩ = .test [g] none sc := rfl
  have ready : ∃ u p, At f u c xs ∧ g.select (f u 0).queue = some p := by
    by_contra never
    have still (u) (le : t ≤ u) : At f u c xs := by
      induction u,le using Nat.le_induction with
      | base => exact start
      | succ u _ ih =>
        apply frozen clk ih ins
        cases e : g.select (f u 0).queue with
        | none => rfl
        | some p => exact (never ⟨u,p,ih,e⟩).elim
    have cap (u p) : (f u 0).sent p ≤ 2 := by
      rcases le_total t u with tu | ut
      · rw [(still u tu).sent]; exact limit p
      · exact (sig.grows ut p).trans (by rw [start.sent]; exact limit p)
    obtain ⟨u,le,heard⟩ := sig.reply cap t i (by rwa [start.sent])
    have wait := still u le
    have hj := (ok.fresh _ hi).2
    rw [wait.used,(fresh (m i) hj).2,Nat.add_zero] at heard
    cases e : g.select (f u 0).queue with
    | some p => exact never ⟨u,p,wait,e⟩
    | none =>
      have no := List.find?_eq_none.mp e (m i) (List.mem_finRange _)
      simp [g,unclassifiedSet,hj,heard] at no
  obtain ⟨u,p,wait,sel⟩ := ready
  have info := List.find?_some sel
  simp only [Bool.and_eq_true,decide_eq_true_eq] at info
  have hp : base.pcls p = .unclassified := by simpa [g,unclassifiedSet] using info.1
  have q : 2 ≤ (f u 0).queue p := info.2
  have pos := sig.heard u (by rw [wait.sent]; exact limit) p (q.trans (Nat.le_add_right _ _))
  rw [wait.sent] at pos
  have hit : m p = i := by
    by_contra ne; rw [(fresh _ (ok.fresh p hp).2).1 ne] at pos; omega
  have eq : p = m i := (inv p).symm.trans (congrArg m hit)
  subst p
  obtain ⟨next,same⟩ := peek clk wait (z := .code (k (m i))::s) ins sel rfl rfl
  exact ⟨u+1,next,by rwa [same]⟩

end EulerianLE.ProbeClock

namespace EulerianLE.ProbeClock
open PairFrame CheckProbe ProbeSignal ProbeMark
variable {d : ℕ} {x : ChunkIO d} {f : PC x} {t : ℕ} {c : Env d} {m : Fin d → Fin d}

private abbrev C (d : ℕ) := Code d (Store d)
private def finish (i j : Fin d) : C d :=
  if j = i then .set (fun s => {s with pcls := Function.update s.pcls i .counting}) .done
  else .set (fun s => {s with pcls := Function.update (Function.update s.pcls i .nonCounting) j .nonCounting, W := s.W ++ [(i,j)]}) .done
private def waiting (s : Store d) (i : Fin d) : C d :=
  .waitAt 2 (unclassifiedSet s) fun j => .recv j 2 (finish i j)
private def touch (i : Fin d) (s : Store d) := {s with probed := Function.update s.probed i true}
private def tagDone (s : Store d) := {s with probeDone := true}
private def loop (k : C d) : C d :=
  .loop (fun c => (firstUnclassified c.store).isSome) probeIter (.set tagDone k)

private theorem two (clk : Clock f) (signals : Signals m f) (inv : Function.Involutive m)
    (ledger : Ledger c.store c.sig c.rho) (ok : Correct m c.store)
    {k : C d} {i : Fin d} (pick : firstUnclassified c.store = some i)
    (a : At f t c [.code (loop k)]) :
    ∃ u w, At f u w [.code (loop k)] ∧ w.store = mark c.store i (m i) ∧ Ledger w.store w.sig w.rho := by
  have hi : c.store.pcls i = .unclassified := by simpa using List.find?_some pick
  have hj := (ok.fresh _ hi).2
  let tail : St d := [.code (loop k)]
  let pre := Code.set (touch i) (.send i (.send i (waiting c.store i)))
  have a1 : At f (t+1) c (.code probeIter::tail) :=
    tau clk a (by simp [RunState.step,bstep,loop,pick,tail]) rfl rfl
  have a2 : At f (t+2) c (.code pre::tail) :=
    tau clk a1 (by simp [RunState.step,bstep,probeIter,pick]; rfl) rfl rfl
  let w := {c with store := touch i c.store}
  have a3 : At f (t+3) w (.code (.send i (.send i (waiting c.store i)))::tail) := tau clk a2 rfl rfl rfl
  let y := sendCtx (sendCtx w i) i
  have a5 : At f (t+5) y (.code (waiting c.store i)::tail) := send clk (send clk a3)
  have eq : y.sig = Function.update c.sig i (c.sig i+2) := by simp [y,w,sendCtx]
  have sent : y.sig i = 2 := by simp [eq,(freshZero ledger i hi).1]
  have lim (p) : y.sig p ≤ 2 := by
    by_cases e : p = i
    · subst p; exact sent.le
    · rw [eq,Function.update_of_ne e]; exact (atMostTwo ledger p).1
  have old (p) (hp : c.store.pcls p = .unclassified) : (p ≠ i → y.sig p = 0) ∧ y.rho p = 0 := by
    obtain ⟨s,r⟩ := freshZero ledger p hp
    exact ⟨fun ne => by rw [eq,Function.update_of_ne ne,s],r⟩
  obtain ⟨u,wait,pos⟩ := respond clk signals inv (k := fun j => .recv j 2 (finish i j)) ok hi lim sent old a5
  have got := receive clk wait pos
  let z := takeCtx (takeCtx y (m i)) (m i)
  let next := {z with store := mark c.store i (m i)}
  have done : At f (u+4) next (.code .done::tail) := by
    refine tau clk got (w := next) ?_ rfl rfl
    by_cases e : m i = i <;> simp only [finish,e,↓reduceIte,RunState.step,bstep,next,mark,z,takeCtx,y,w,sendCtx,touch]
  refine ⟨u+5,next,tau clk done rfl rfl rfl,rfl,?_⟩
  have recv : z.rho = Function.update c.rho (m i) (c.rho (m i)+2) := by simp [z,takeCtx,y,sendCtx,w]
  change Ledger (mark c.store i (m i)) y.sig z.rho
  rw [eq,recv]; exact advance ledger i (m i) hi hj

private def afterText (d : ℕ) : C d :=
  match chunkCode d .check with
  | .set _ (.set _ (.resetCounters (.loop _ _ (.set _ k)))) => k
  | _ => .done

end EulerianLE.ProbeClock

namespace EulerianLE.CheckCycles
open CheckProbe
variable {d : ℕ}

/-- Keep matching edges and probe arcs in separate relations: the same pair
can occur in both and then forms a genuine two-edge cycle. -/
def Edge (M : Pairs d) (p q : Fin d) := (p,q) ∈ M ∨ (q,p) ∈ M

theorem lookupSound {M : Pairs d} {p q} (hit : otherEnd M p = some q) : Edge M p q := by
  induction M with
  | nil => contradiction
  | cons a M ih => obtain ⟨i,j⟩ := a; by_cases hi : i=p
                   · simp [otherEnd,List.findSome?,hi] at hit; subst i; subst j; exact Or.inl List.mem_cons_self
                   · by_cases hj : j=p
                     · simp [otherEnd,List.findSome?,hi,hj] at hit; subst j; subst i; exact Or.inr List.mem_cons_self
                     · obtain h|h := ih (by simpa [otherEnd,List.findSome?,hi,hj] using hit)
                       exact Or.inl (List.mem_cons_of_mem _ h); exact Or.inr (List.mem_cons_of_mem _ h)

theorem leftIn {M : Pairs d} {p q} (edge : Edge M p q) : p ∈ ends M := by
  rcases edge with h|h <;> apply List.mem_flatMap.mpr
  · exact ⟨_,h,by simp⟩
  · exact ⟨_,h,by simp⟩

theorem lookup {M : Pairs d} {p q} (nd : (ends M).Nodup) (edge : Edge M p q) : otherEnd M p = some q := by
  induction M with
  | nil => simp [Edge] at edge
  | cons a M ih =>
    obtain ⟨i,j⟩ := a; change (i::j::ends M).Nodup at nd; simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    rcases edge with h|h <;> rcases List.mem_cons.mp h with eq|h
    · cases eq; simp [otherEnd,List.findSome?]
    · have e : Edge M p q := Or.inl h; have no := leftIn e
      have h1 : i ≠ p := by rintro rfl; exact nd.1.2 no
      have h2 : j ≠ p := by rintro rfl; exact nd.2.1 no
      simpa [otherEnd,List.findSome?,h1,h2] using ih nd.2.2 e
    · cases eq; simp [otherEnd,List.findSome?,nd.1.1]
    · have e : Edge M p q := Or.inr h; have no := leftIn e
      have h1 : i ≠ p := by rintro rfl; exact nd.1.2 no
      have h2 : j ≠ p := by rintro rfl; exact nd.2.1 no
      simpa [otherEnd,List.findSome?,h1,h2] using ih nd.2.2 e

theorem reverseLookup {M : Pairs d} {p q} (nd : (ends M).Nodup) (hit : otherEnd M p = some q) : otherEnd M q = some p :=
  lookup nd (Or.symm (lookupSound hit))

/-- One matched edge and then one W edge per traversal step. The accumulator
is represented explicitly, so `gammaCycle` need not return a sorted list. -/
inductive Tour (M W : Pairs d) (root : Fin d) : Fin d → List (Fin d) → Prop where
  | close {x y} : Edge M x y → Edge W y root → Tour M W root x [y,x]
  | more {x y z vs} : Edge M x y → Edge W y z → Tour M W root z vs → Tour M W root x (vs ++ [y,x])

private theorem witness (M W : Pairs d) (p : Fin d) (fuel : ℕ) (x : Fin d) (acc vs : List (Fin d))
    (ok : cycleAux M W p fuel x acc = some vs) : ∃ walk, Tour M W p x walk ∧ vs = walk ++ acc := by
  induction fuel generalizing x acc vs with
  | zero => contradiction
  | succ n ih =>
    simp only [cycleAux] at ok
    cases hm : otherEnd M x with
    | none => simp [hm] at ok
    | some y =>
      cases hw : otherEnd W y with
      | none => simp [hm,hw] at ok
      | some z =>
        by_cases eq : z=p
        · subst z; simp [hm,hw] at ok; exact ⟨_,.close (lookupSound hm) (lookupSound hw),ok.symm⟩
        · obtain ⟨walk,t,h⟩ := ih _ _ _ (by simpa [hm,hw,eq] using ok)
          exact ⟨_,.more (lookupSound hm) (lookupSound hw) t,by simpa using h⟩

theorem reported {M W : Pairs d} {p vs} (hit : gammaCycle M W p = some vs) : Tour M W p p vs := by
  obtain ⟨walk,t,e⟩ := witness M W p (d+1) p [] vs hit; simpa [e] using t

inductive Connected (M W : Pairs d) : Fin d → Fin d → Prop where
  | refl (p) : Connected M W p p
  | matchEdge {p q} : Edge M p q → Connected M W p q
  | arc {p q} : Edge W p q → Connected M W p q
  | symm {p q} : Connected M W p q → Connected M W q p
  | trans {p q r} : Connected M W p q → Connected M W q r → Connected M W p r

private theorem fromRoot {M W root x vs} (t : Tour (d := d) M W root x vs) : ∀ p ∈ vs, Connected M W x p := by
  induction t with
  | close m _ => intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl; exact .matchEdge m; exact .refl _
  | more m w _ ih =>
    intro p hp; simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with h|rfl|rfl
    · exact (.matchEdge m : Connected _ _ _ _).trans ((Connected.arc w).trans (ih p h))
    · exact .matchEdge m
    · exact .refl _

private theorem startMem {M W root x vs} (t : Tour (d := d) M W root x vs) : x ∈ vs := by cases t <;> simp

private theorem partnerM {M W root x vs} (t : Tour (d := d) M W root x vs) : ∀ p ∈ vs, ∃ q ∈ vs, Edge M p q := by
  induction t with
  | close m _ => intro p hp; simp at hp; rcases hp with rfl|rfl; exact ⟨_,by simp,Or.symm m⟩; exact ⟨_,by simp,m⟩
  | more m _ _ ih =>
    intro p hp; simp at hp; rcases hp with h|rfl|rfl
    · obtain ⟨q,hq,e⟩ := ih p h; exact ⟨q,by simp [hq],e⟩
    · exact ⟨_,by simp,Or.symm m⟩
    · exact ⟨_,by simp,m⟩

private theorem partnerW {M W root x vs} (t : Tour (d := d) M W root x vs) :
    (∃ q ∈ vs, Edge W root q) ∧ ∀ p ∈ vs, p=x ∨ ∃ q ∈ root::vs, Edge W p q := by
  induction t with
  | close _ w =>
    refine ⟨⟨_,by simp,Or.symm w⟩,?_⟩; intro p hp; simp at hp; rcases hp with rfl|rfl
    · exact Or.inr ⟨_,by simp,w⟩
    · exact Or.inl rfl
  | @more x y z vs m w t ih =>
    obtain ⟨⟨q,hq,eq⟩,inside⟩ := ih; refine ⟨⟨q,by simp [hq],eq⟩,?_⟩; intro p hp; simp at hp
    rcases hp with h|rfl|rfl
    · rcases inside p h with rfl|⟨v,hv,e⟩
      · exact Or.inr ⟨_,by simp,Or.symm w⟩
      · exact Or.inr ⟨v,by simpa only [List.mem_cons,List.mem_append] using (show v=root ∨ v∈vs ∨ v∈[y,x] from (List.mem_cons.mp hv).imp_right Or.inl),e⟩
    · exact Or.inr ⟨z,by simp [startMem t],w⟩
    · exact Or.inl rfl

/-- Each report is a whole connected component, perfectly paired internally
by both colors. No converse or simplicity theorem for the traversal needed. -/
structure Support (M W : Pairs d) (vs : List (Fin d)) : Prop where
  inside : ∀ p ∈ vs, ∀ q ∈ vs, Connected M W p q
  matched : ∀ p ∈ vs, ∃ q ∈ vs, Edge M p q
  probed : ∀ p ∈ vs, ∃ q ∈ vs, Edge W p q

theorem support {M W : Pairs d} {p vs} (hit : gammaCycle M W p = some vs) : p ∈ vs ∧ Support M W vs := by
  have t := reported hit; refine ⟨startMem t,fun a ha b hb => (fromRoot t a ha).symm.trans (fromRoot t b hb),partnerM t,?_⟩
  intro a ha; rcases (partnerW t).2 a ha with rfl|⟨q,hq,e⟩; exact (partnerW t).1
  exact ⟨q,(List.mem_cons.mp hq).elim (fun eq => eq ▸ startMem t) id,e⟩

private theorem closedEdge {M : Pairs d} {vs : List (Fin d)} (nd : (ends M).Nodup)
    (perfect : ∀ p ∈ vs, ∃ q ∈ vs, Edge M p q) {p q} (e : Edge M p q) : p ∈ vs ↔ q ∈ vs := by
  have one {a b} (ed : Edge M a b) (ha : a ∈ vs) : b ∈ vs := by
    obtain ⟨v,hv,ev⟩ := perfect a ha; have h := (lookup nd ed).symm.trans (lookup nd ev); cases h; exact hv
  exact ⟨one e,one (Or.symm e)⟩

theorem closed {M W : Pairs d} {vs : List (Fin d)} (nd : (ends M).Nodup) (nw : (ends W).Nodup) (s : Support M W vs)
    {p q} (con : Connected M W p q) : p ∈ vs ↔ q ∈ vs := by
  induction con with
  | refl => rfl
  | matchEdge e => exact closedEdge nd s.matched e
  | arc e => exact closedEdge nw s.probed e
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij

private def report (M W : Pairs d) (p : Fin d) := (gammaCycle M W p).bind fun vs =>
  if vs.all (fun q => decide (p ≤ q)) then some vs else none

private theorem reportSpec {M W : Pairs d} {p vs} (h : report M W p = some vs) :
    p ∈ vs ∧ Support M W vs ∧ ∀ q ∈ vs, p ≤ q := by
  unfold report at h; cases he : gammaCycle M W p with
  | none => simp [he] at h
  | some l => simp only [he,Option.bind_some] at h; split at h
              · rename_i ok; cases h; obtain ⟨mem,s⟩ := support he; exact ⟨mem,s,by simpa using ok⟩
              · contradiction

theorem distinctReports {M W : Pairs d} (nd : (ends M).Nodup) (nw : (ends W).Nodup) :
    (gammaCycles M W).Pairwise List.Disjoint := by
  suffices ∀ xs : List (Fin d), xs.Nodup → (xs.filterMap (report M W)).Pairwise List.Disjoint from this _ (List.nodup_finRange _)
  intro xs hn; induction xs with
  | nil => exact .nil
  | cons p xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp hn; cases hp : report M W p with
    | none => simpa [List.filterMap,hp] using ih tail
    | some a =>
      simp only [List.filterMap,hp,List.pairwise_cons]; refine ⟨?_,ih tail⟩
      intro b hb x ha hx; obtain ⟨q,hq,hb⟩ := List.mem_filterMap.mp hb
      obtain ⟨pa,sa,ma⟩ := reportSpec hp; obtain ⟨qb,sb,mb⟩ := reportSpec hb
      have qa := (closed nd nw sa (sb.inside x hx q qb)).mp ha
      have pb := (closed nd nw sb (sa.inside x ha p pa)).mp hx
      exact fresh ((le_antisymm (ma _ qa) (mb _ pb)).symm ▸ hq)

theorem supportOfMem {M W : Pairs d} {vs} (h : vs ∈ gammaCycles M W) : Support M W vs ∧ ∃ p, p ∈ vs := by
  change vs ∈ (List.finRange d).filterMap (report M W) at h
  obtain ⟨p,_,hr⟩ := List.mem_filterMap.mp h; obtain ⟨mem,s,_⟩ := reportSpec hr
  exact ⟨s,⟨p,mem⟩⟩

end EulerianLE.CheckCycles

namespace EulerianLE.CheckOrient
open CheckProbe CheckCycles
variable {d : ℕ}

private theorem separate (M : Pairs d) : (ends M).Perm (M.map Prod.fst ++ M.map Prod.snd) := by
  induction M with
  | nil => rfl
  | cons a M ih => exact (ih.cons _ |>.cons _).trans (List.perm_middle.symm.cons _)

private theorem rotate {α : Type} (xs : List α) : (xs.rotateLeft 1).Perm xs := by
  simp only [List.rotateLeft]; split
  · rfl
  · exact List.perm_append_comm.trans (by rw [List.take_append_drop])

/-- Rotation changes which head is paired with each tail but preserves every
endpoint, including multiplicity. No assumptions about the sort order. -/
theorem orientArcs (arcs : Pairs d) : (ends ((arcs.zip (arcs.rotateLeft 1)).map fun ab => (ab.1.2,ab.2.1))).Perm (ends arcs) := by
  have rot := rotate arcs; have len := rot.length_eq
  apply (separate _).trans; apply List.perm_append_comm.trans; apply List.Perm.trans _ (separate arcs).symm
  apply List.Perm.append
  · change (((arcs.zip (arcs.rotateLeft 1)).map _).map Prod.snd).Perm _
    have e := congrArg (List.map Prod.fst) (List.map_snd_zip (le_of_eq len)); simp only [List.map_map] at e ⊢
    exact (e ▸ rot.map Prod.fst : _)
  · have e := congrArg (List.map Prod.snd) (List.map_fst_zip (le_of_eq len.symm)); simp only [List.map_map] at e ⊢
    exact List.Perm.of_eq e

private theorem memEnds {M : Pairs d} {p} : p ∈ ends M ↔ ∃ q, Edge M p q := by
  constructor
  · intro h; obtain ⟨⟨a,b⟩,ha,mem⟩ := List.mem_flatMap.mp h; simp at mem; rcases mem with rfl|rfl
    exact ⟨_,Or.inl ha⟩; exact ⟨_,Or.inr ha⟩
  · rintro ⟨q,h|h⟩ <;> apply List.mem_flatMap.mpr <;> exact ⟨_,h,by simp⟩

private def restrict (M : Pairs d) (f : Fin d → Bool) := M.filter fun a => f a.1 && f a.2
private theorem restrictNodup (M : Pairs d) (f : Fin d → Bool) (nd : (ends M).Nodup) : (ends (restrict M f)).Nodup :=
  (show (restrict M f).Sublist M from List.filter_sublist).flatMap _ |>.nodup nd
private theorem restrictEdge {M : Pairs d} {f : Fin d → Bool} {p q} : Edge (restrict M f) p q ↔ Edge M p q ∧ f p ∧ f q := by
  simp only [Edge,restrict,List.mem_filter,Bool.and_eq_true]; aesop
private theorem restrictEnds {M : Pairs d} {f : Fin d → Bool} {p} : p ∈ ends (restrict M f) ↔ ∃ q, Edge M p q ∧ f p ∧ f q := by simp only [memEnds,restrictEdge]

private theorem unique {M : Pairs d} (nd : (ends M).Nodup) {p q r} (e : Edge M p q) (h : Edge M p r) : q=r :=
  Option.some.inj ((lookup nd e).symm.trans (lookup nd h))

/-- Reorient one support. Only its internal edges are removed. The two
internal perfect matchings need not have the same order or directions. -/
theorem orientPairing {M W : Pairs d} {vs : List (Fin d)} (hp : IsPairing M) (nw : (ends W).Nodup)
    (coveredM : ∀ p ∈ vs, ∃ q ∈ vs, Edge M p q) (coveredW : ∀ p ∈ vs, ∃ q ∈ vs, Edge W p q) : IsPairing (orientCycle M W vs) := by
  let outside := restrict M fun p => decide (p ∉ vs)
  let inside := restrict W fun p => decide (p ∈ vs)
  let arcs := inside.mergeSort lexLe
  have nm := hp.nodup_iff.mpr (List.nodup_finRange _)
  have inner (p : Fin d) : p ∈ ends inside ↔ p ∈ vs := by
    rw [show inside = _ from rfl,restrictEnds]; simp only [decide_eq_true_eq]
    exact ⟨fun ⟨_,_,h,_⟩ => h,fun h => by obtain ⟨q,hq,e⟩ := coveredW p h; exact ⟨q,e,h,hq⟩⟩
  have outer (p : Fin d) : p ∈ ends outside ↔ p ∉ vs := by
    change p ∈ ends (restrict M _) ↔ _; rw [restrictEnds]; simp only [decide_eq_true_eq]
    refine ⟨fun ⟨_,_,h,_⟩ => h,fun h => ?_⟩
    have present : p ∈ ends M := hp.mem_iff.mpr (List.mem_finRange p)
    obtain ⟨q,e⟩ := memEnds.mp present; refine ⟨q,e,h,?_⟩; intro hq
    obtain ⟨r,hr,er⟩ := coveredM q hq; exact h ((unique nm (Or.symm e) er).symm ▸ hr)
  have perm : (ends (orientCycle M W vs)).Perm (ends outside ++ ends inside) := by
    have hp' := (orientArcs arcs).trans (List.Perm.flatMap_right _ (List.mergeSort_perm inside lexLe))
    convert hp'.append_left (ends outside) using 1 <;> simp [orientCycle,outside,inside,arcs,ends,restrict,Bool.decide_and]
  apply perm.trans
  apply (List.perm_ext_iff_of_nodup _ (List.nodup_finRange d)).mpr
  · intro p; by_cases h : p ∈ vs <;> simp [inner,outer,h]
  · apply List.nodup_append.mpr; refine ⟨restrictNodup _ _ nm,restrictNodup _ _ nw,?_⟩
    intro p hp q hq e; subst q; exact (outer p |>.mp hp) (inner p |>.mp hq)

private theorem retained {M W : Pairs d} {a b} {vs : List (Fin d)} (e : Edge M a b) (ha : a ∉ vs) (hb : b ∉ vs) : Edge (orientCycle M W vs) a b := by
  rcases e with e|e
  · left; apply List.mem_append_left; exact List.mem_filter.mpr ⟨e,by simp [ha,hb]⟩
  · right; apply List.mem_append_left; exact List.mem_filter.mpr ⟨e,by simp [ha,hb]⟩

/-- `orientAll` folds over the *original* supports, not supports recomputed
after each repair. Their disjointness keeps both endpoints of every matching
edge needed by the remaining supports intact. -/
theorem orientAllPairing (s : Store d) (hp : IsPairing s.pi) (nw : (ends s.W).Nodup) : IsPairing (orientAll s).pi := by
  suffices fold : ∀ (vs : List (List (Fin d))) (M : Pairs d), IsPairing M → vs.Pairwise List.Disjoint →
      (∀ c ∈ vs, ∀ p ∈ c, ∃ q ∈ c, Edge M p q) → (∀ c ∈ vs, ∀ p ∈ c, ∃ q ∈ c, Edge s.W p q) →
      IsPairing (vs.foldl (fun m v => orientCycle m s.W v) M) by
    exact fold _ _ hp (distinctReports (hp.nodup_iff.mpr (List.nodup_finRange d)) nw)
      (fun _ h => (supportOfMem h).1.matched) (fun _ h => (supportOfMem h).1.probed)
  intro vs M pm dis hm hw; induction vs generalizing M with
  | nil => exact pm
  | cons c vs ih =>
    obtain ⟨notTouch,ds⟩ := List.pairwise_cons.mp dis
    apply ih _ (orientPairing pm nw (hm _ List.mem_cons_self) (hw _ List.mem_cons_self)) ds
    · intro v hv p h; obtain ⟨q,hq,e⟩ := hm v (List.mem_cons_of_mem _ hv) p h
      exact ⟨q,hq,retained e (fun bad => notTouch v hv bad h) (fun bad => notTouch v hv bad hq)⟩
    · exact fun v hv => hw _ (List.mem_cons_of_mem _ hv)

/-- Splicing two distinct stored pairs swaps their second endpoints, including
when one edge of the other color has the same endpoints. -/
theorem splicePairing {M : Pairs d} {a b} (pm : IsPairing M) (ha : a ∈ M) (hb : b ∈ M) (ne : a ≠ b) : IsPairing (splice M a b) := by
  have hb' : b ∈ M.erase a := List.mem_erase_of_ne (Ne.symm ne) |>.mpr hb
  let rest := (M.erase a).erase b
  have order : M.Perm (a::b::rest) := (List.perm_cons_erase ha).trans ((List.perm_cons_erase hb').cons a)
  have swapped : (ends [(a.1,b.2),(b.1,a.2)]).Perm (ends [a,b]) := by
    change [a.1,b.2,b.1,a.2].Perm [a.1,a.2,b.1,b.2]; apply List.Perm.cons; exact List.reverse_perm [a.2,b.1,b.2]
  change (ends (splice M a b)).Perm _
  have perm : (ends (splice M a b)).Perm (ends M) := by
    apply List.Perm.trans _ (List.Perm.flatMap_right _ order.symm)
    change (ends (rest ++ [(a.1,b.2),(b.1,a.2)])).Perm (ends [a,b] ++ ends rest)
    rw [ends,List.flatMap_append]; exact List.perm_append_comm.trans (swapped.append_right _)
  exact perm.trans pm

end EulerianLE.CheckOrient

namespace EulerianLE.CheckMerge
open CheckProbe CheckCycles CheckOrient
variable {d : ℕ}

/-- A finite set closed under a perfect matching has even cardinality. The
matching need only be perfect *on the set*. -/
private theorem evenCard (M : Pairs d) (nd : (ends M).Nodup) (K : Finset (Fin d))
    (cover : ∀ p ∈ K, ∃ q ∈ K, Edge M p q) : Even K.card := by
  let pairs := M.filter fun a => decide (a.1 ∈ K ∧ a.2 ∈ K)
  have nd' : (ends pairs).Nodup := (show pairs.Sublist M from List.filter_sublist).flatMap _ |>.nodup nd
  have same : (ends pairs).toFinset = K := by
    ext p; simp only [List.mem_toFinset]; constructor
    · intro h; obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp h; obtain ⟨_,both⟩ := List.mem_filter.mp ha
      simp only [decide_eq_true_eq] at both; simp at hp; rcases hp with rfl|rfl; exact both.1; exact both.2
    · intro hp; obtain ⟨q,hq,e|e⟩ := cover p hp <;> apply List.mem_flatMap.mpr <;> exact ⟨_,List.mem_filter.mpr ⟨e,by simp [hp,hq]⟩,by simp⟩
  have length (ps : Pairs d) : (ends ps).length = ps.length+ps.length := by
    induction ps with | nil => rfl | cons a ps ih => change (ends ps).length+2 = _; simp [ih]; omega
  rw [←same,List.toFinset_card_of_nodup nd',length]; exact ⟨_,rfl⟩

private theorem leftover {M : Pairs d} {a b : Fin d × Fin d} {p q} (e : Edge M p q)
    (a1 : p ≠ a.1) (a2 : p ≠ a.2) (b1 : p ≠ b.1) (b2 : p ≠ b.2) : Edge ((M.erase a).erase b) p q := by
  rcases e with h|h
  · left; apply (List.mem_erase_of_ne _).mpr; apply (List.mem_erase_of_ne _).mpr; exact h
    · intro eq; exact a1 (congrArg Prod.fst eq)
    · intro eq; exact b1 (congrArg Prod.fst eq)
  · right; apply (List.mem_erase_of_ne _).mpr; apply (List.mem_erase_of_ne _).mpr; exact h
    · intro eq; exact a2 (congrArg Prod.snd eq)
    · intro eq; exact b2 (congrArg Prod.snd eq)

/-- Removing one matching edge from each of two disjoint reported supports
doesn't disconnect either selected edge's endpoints. If it did, the W edges
would perfectly pair one component, but the old M edges would pair that same
component minus a single vertex. This includes a support of just two ports. -/
theorem reconnect {M W : Pairs d} {vs : List (Fin d)} (s : Support M W vs)
    (nm : (ends M).Nodup) (nw : (ends W).Nodup) (a b : Fin d × Fin d) (ha : a ∈ M)
    (a1 : a.1 ∈ vs) (a2 : a.2 ∈ vs) (b1 : b.1 ∉ vs) (b2 : b.2 ∉ vs) :
    Connected ((M.erase a).erase b) W a.1 a.2 := by
  classical
  let R := (M.erase a).erase b
  let K := vs.toFinset.filter fun p => Connected R W a.1 p
  have mem (p) : p ∈ K ↔ p ∈ vs ∧ Connected R W a.1 p := by simp [K]
  have self : a.1 ∈ K := (mem _).mpr ⟨a1,.refl _⟩
  by_contra no
  have away : a.2 ∉ K := fun h => no ((mem _).mp h).2
  have even := evenCard W nw K fun p hp => by
    obtain ⟨vp,conn⟩ := (mem _).mp hp; obtain ⟨q,vq,e⟩ := s.probed p vp
    exact ⟨q,(mem _).mpr ⟨vq,conn.trans (.arc e)⟩,e⟩
  have odd := evenCard M nm (K.erase a.1) fun p hp => by
    obtain ⟨p1,pk⟩ := Finset.mem_erase.mp hp; obtain ⟨vp,conn⟩ := (mem _).mp pk
    have p2 : p ≠ a.2 := by rintro rfl; exact away pk
    obtain ⟨q,vq,e⟩ := s.matched p vp
    have er : Edge R p q := leftover e p1 p2 (by rintro rfl; exact b1 vp) (by rintro rfl; exact b2 vp)
    have q1 : q ≠ a.1 := by
      intro h; subst q; have old : Edge M a.1 a.2 := Or.inl (by simpa using ha)
      exact p2 (Option.some.inj ((lookup nm (Or.symm e)).symm.trans (lookup nm old)))
    exact ⟨q,Finset.mem_erase.mpr ⟨q1,(mem _).mpr ⟨vq,conn.trans (.matchEdge er)⟩⟩,e⟩
  obtain ⟨u,hu⟩ := even; obtain ⟨v,hv⟩ := odd; have := Finset.card_erase_add_one self; omega

theorem liftConnected {M N W : Pairs d} (edges : ∀ a ∈ M, Connected N W a.1 a.2) {p q} (con : Connected M W p q) : Connected N W p q := by
  induction con with
  | refl => exact .refl _
  | arc e => exact .arc e
  | matchEdge e => rcases e with e|e; exact edges _ e; exact (edges _ e).symm
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij

theorem choose {M W : Pairs d} {vs} (nd : (ends M).Nodup) (mem : vs ∈ gammaCycles M W) : ∃ a ∈ M,
    firstPairWith M (fun p => decide (p ∈ vs)) = some a ∧ a.1 ∈ vs ∧ a.2 ∈ vs := by
  obtain ⟨s,p,hp⟩ := supportOfMem mem; obtain ⟨q,hq,e⟩ := s.matched p hp
  have ex : ∃ a ∈ M, a.1 ∈ vs := by rcases e with e|e; exact ⟨_,e,hp⟩; exact ⟨_,e,hq⟩
  obtain ⟨w,hw,hv⟩ := ex
  let pred := fun i => decide (i ∈ vs) && M.any (fun a => decide (a.1 = i))
  cases h : (List.finRange d).find? pred with
  | none => have bad := List.find?_eq_none.mp h w.1 (List.mem_finRange _); have any : M.any (fun a => decide (a.1 = w.1)) := List.any_eq_true.mpr ⟨w,hw,by simp⟩; simp [pred,hv,any] at bad
  | some i =>
    have both := List.find?_some h; simp only [pred,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at both
    cases ha : M.find? (fun a => decide (a.1 = i)) with
    | none => obtain ⟨a,mem',eq⟩ := both.2; have := List.find?_eq_none.mp ha a mem'; simp [eq] at this
    | some a => have ma := List.mem_of_find?_eq_some ha; have eq : a.1 = i := by simpa using List.find?_some ha
                have av : a.1 ∈ vs := eq ▸ both.1
                refine ⟨a,ma,?_,av,?_⟩
                · unfold firstPairWith; change ((List.finRange d).find? pred).bind _ = _; simp [h,ha]
                · obtain ⟨r,hr,er⟩ := s.matched a.1 av; have ea : Edge M a.1 a.2 := Or.inl (by simpa using ma)
                  exact (Option.some.inj ((lookup nd er).symm.trans (lookup nd ea))) ▸ hr

private noncomputable def disconnected (M W : Pairs d) : Finset (Fin d × Fin d) := by
  classical exact Finset.univ.filter fun (p,q) => ¬ Connected M W p q

noncomputable def rank (s : Store d) := (disconnected s.pi s.W).card

private theorem spliceProgress {M W : Pairs d} {A B : List (Fin d)} (sa : Support M W A) (sb : Support M W B) (dis : A.Disjoint B)
    (nd : (ends M).Nodup) (nw : (ends W).Nodup) (a b : Fin d × Fin d) (ha : a ∈ M) (hb : b ∈ M)
    (a1 : a.1 ∈ A) (a2 : a.2 ∈ A) (b1 : b.1 ∈ B) (b2 : b.2 ∈ B) :
    (disconnected (splice M a b) W).card < (disconnected M W).card := by
  classical
  let R := (M.erase a).erase b; let N := splice M a b
  have extend {p q} (c : Connected R W p q) : Connected N W p q := by
    apply liftConnected _ c; intro e he; apply Connected.matchEdge; left; exact List.mem_append_left _ he
  have pathA := extend (reconnect sa nd nw a b ha a1 a2 (fun h => dis h b1) (fun h => dis h b2))
  have pathB := reconnect sb nd nw b a hb b1 b2 (dis a1) (dis a2)
  have eb : Connected N W b.1 b.2 := extend (by simpa [R,List.erase_comm] using pathB)
  have liftOld {p q} (c : Connected M W p q) : Connected N W p q := by
    apply liftConnected _ c; intro e he
    by_cases h : e=a
    · subst e; exact pathA
    by_cases j : e=b
    · subst e; exact eb
    apply extend; apply Connected.matchEdge; left
    exact (List.mem_erase_of_ne j).mpr ((List.mem_erase_of_ne h).mpr (by simpa using he))
  have newEdge : Connected N W a.1 b.2 := .matchEdge (Or.inl (by simp [N,splice]))
  have oldNo : ¬ Connected M W a.1 b.2 := fun c => dis ((closed nd nw sa c).mp a1) b2
  apply Finset.card_lt_card
  have sub : disconnected N W ⊆ disconnected M W := by
    intro v; simp only [disconnected,Finset.mem_filter,Finset.mem_univ,true_and]; exact fun h c => h (liftOld c)
  apply (Finset.ssubset_iff_of_subset sub).mpr; exact ⟨(a.1,b.2),by simp [disconnected,oldNo],by simp [disconnected,newEdge]⟩

/-- Each actual pass through Program 4’s merge loop strictly decreases the
number of disconnected ordered pairs. This does not require a completeness
claim for the executable cycle enumeration. -/
theorem mergeProgress (s : Store d) (hp : IsPairing s.pi) (nw : (ends s.W).Nodup) (two : twoCycles s = true) :
    rank (mergeStep s) < rank s ∧ IsPairing (mergeStep s).pi ∧ (mergeStep s).W = s.W := by
  have nd := hp.nodup_iff.mpr (List.nodup_finRange _)
  cases h : gammaCycles s.pi s.W with
  | nil => simp [twoCycles,h] at two
  | cons A rest => cases rest with
    | nil => simp [twoCycles,h] at two
    | cons B more =>
      have ma : A ∈ gammaCycles s.pi s.W := by simp [h]
      have mb : B ∈ gammaCycles s.pi s.W := by simp [h]
      obtain ⟨a,ha,pa,a1,a2⟩ := choose nd ma; obtain ⟨b,hb,pb,b1,b2⟩ := choose nd mb
      have dis := distinctReports nd nw; rw [h] at dis
      have ab := (List.pairwise_cons.mp dis).1 B List.mem_cons_self
      have ne : a ≠ b := by rintro rfl; exact ab a1 b1
      simp only [mergeStep,h,pa,pb]; exact ⟨spliceProgress (supportOfMem ma).1 (supportOfMem mb).1 ab nd nw a b ha hb a1 a2 b1 b2,splicePairing hp ha hb ne,trivial⟩

private theorem changesOnlyPi (s : Store d) : mergeStep s = {s with pi := (mergeStep s).pi} := by
  unfold mergeStep; cases h : gammaCycles s.pi s.W with
  | nil => rfl
  | cons a tl => cases tl with
    | nil => rfl
    | cons b rest => dsimp only; cases firstPairWith s.pi (fun p => decide (p ∈ a)) <;> cases firstPairWith s.pi (fun p => decide (p ∈ b)) <;> rfl

inductive MergesTo : Store d → Store d → Prop where
  | done {s} : twoCycles s = false → MergesTo s s
  | pass {s t} : twoCycles s = true → MergesTo (mergeStep s) t → MergesTo s t

theorem exits (s : Store d) (hp : IsPairing s.pi) (nw : (ends s.W).Nodup) :
    ∃ t, MergesTo s t ∧ twoCycles t = false ∧ IsPairing t.pi ∧ t = {s with pi := t.pi} := by
  cases h : twoCycles s with
  | false => exact ⟨s,.done h,h,hp,rfl⟩
  | true =>
    obtain ⟨lt,pair,keep⟩ := mergeProgress s hp nw h
    obtain ⟨t,path,stop,ok,store⟩ := exits (mergeStep s) pair (by rwa [keep])
    refine ⟨t,.pass h path,stop,ok,?_⟩
    calc t = {mergeStep s with pi := t.pi} := store
         _ = {s with pi := t.pi} := congrArg (fun w : Store d => {w with pi := t.pi}) (changesOnlyPi s)
termination_by rank s

/-- Realization of the silent loop in the standalone interpreter. No sends,
observations, consumptions, or deliveries occur along this path. -/
theorem execute {O : Type} {s t : Store d} (path : MergesTo s t) {code k : Code d (Store d)} {s₀ : Store d} {out : Ctx d (Store d) → O}
    {σ ρ rest} {c : LConfig (code.prog s₀ out)}
    (hs : c.status = .running ⟨⟨s,σ,ρ⟩,.code (.loop (fun ctx => twoCycles ctx.store) (.set mergeStep .done) k)::rest,none⟩) :
    Relation.ReflTransGen (fun a b : LConfig (code.prog s₀ out) => a.opStep = some b) c
      {c with status := .running ⟨⟨t,σ,ρ⟩,.code k::rest,none⟩} := by
  let loop : Code d (Store d) := .loop (fun ctx => twoCycles ctx.store) (.set mergeStep .done) k
  induction path generalizing c with
  | done stop => apply Relation.ReflTransGen.single; simp [LConfig.opStep,hs,Code.prog,RunState.step,bstep,stop]
  | @pass s t go _ ih =>
    let a : LConfig (code.prog s₀ out) := {c with status := .running ⟨⟨s,σ,ρ⟩,.code (.set mergeStep .done):: .code loop :: rest,none⟩}
    let b : LConfig (code.prog s₀ out) := {c with status := .running ⟨⟨mergeStep s,σ,ρ⟩,.code .done:: .code loop :: rest,none⟩}
    let e : LConfig (code.prog s₀ out) := {c with status := .running ⟨⟨mergeStep s,σ,ρ⟩,.code loop :: rest,none⟩}
    have one : c.opStep = some a := by simp [LConfig.opStep,hs,Code.prog,RunState.step,bstep,go,a,loop]
    apply Relation.ReflTransGen.head (b := a) one
    apply Relation.ReflTransGen.head (b := b) (by rfl)
    apply Relation.ReflTransGen.head (b := e) (by rfl)
    exact ih (c := e) rfl

end EulerianLE.CheckMerge

namespace EulerianLE.GammaReport
open Function CheckProbe CheckCycles
variable {d : ℕ} {M W : Pairs d}

/-- A nonempty set covered internally by both colors contains a whole cycle. -/
def Covers (M : Pairs d) (K : Finset (Fin d)) := ∀ i ∈ K, ∃ j ∈ K, Edge M i j

private def flip (M : Pairs d) (i : Fin d) := (otherEnd M i).getD i

private theorem inv (nm : (ends M).Nodup) : Involutive (flip M) := by
  intro i; unfold flip
  cases e : otherEnd M i with
  | none => simp [e]
  | some j => simp [reverseLookup nm e]

theorem reportIn (nm : (ends M).Nodup) (nw : (ends W).Nodup) {K : Finset (Fin d)}
    (ne : K.Nonempty) (km : Covers M K) (kw : Covers W K) :
    ∃ vs ∈ gammaCycles M W, ∀ i ∈ vs, i ∈ K := by
  let p := K.min' ne
  let f := flip W ∘ flip M
  have inj : Injective f := (inv nw).injective.comp (inv nm).injective
  have trace (n fuel : ℕ) (x : Fin d) (acc : List (Fin d)) (hx : x ∈ K) (ha : ∀ i ∈ acc, i ∈ K)
      (lt : n < fuel) (back : f^[n+1] x = p) :
      ∃ vs, cycleAux M W p fuel x acc = some vs ∧ ∀ i ∈ vs, i ∈ K := by
    induction fuel generalizing n x acc with
    | zero => omega
    | succ fuel ih =>
      obtain ⟨y,hy,e⟩ := km x hx
      obtain ⟨z,hz,g⟩ := kw y hy
      have m := lookup nm e; have w := lookup nw g
      have step : f x = z := by simp [f,flip,m,w]
      have next : ∀ i ∈ y :: x :: acc, i ∈ K := by
        intro i hi; simp only [List.mem_cons] at hi
        rcases hi with rfl|rfl|h; exact hy; exact hx; exact ha i h
      simp only [cycleAux,m,w]
      split
      · exact ⟨_,rfl,next⟩
      · rw [iterate_succ_apply,step] at back
        cases n with
        | zero => exact False.elim (by apply ‹z ≠ p›; exact back)
        | succ n => exact ih n z _ hz next (by omega) back
  have le : minimalPeriod f p ≤ d := by simpa using (minimalPeriod_le_card (f := f) (x := p))
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (minimalPeriod_pos_of_mem_periodicPts (inj.mem_periodicPts p)).ne'
  have back : f^[k.succ] p = p := by rw [← hk]; exact isPeriodicPt_minimalPeriod f p
  obtain ⟨vs,hit,sub⟩ := trace k (d+1) p [] (Finset.min'_mem _ ne) (by simp) (by omega) back
  change gammaCycle M W p = some vs at hit
  have least : vs.all (fun q => decide (p ≤ q)) = true :=
    List.all_eq_true.mpr fun q hq => decide_eq_true (Finset.min'_le K q (sub q hq))
  exact ⟨vs,List.mem_filterMap.mpr ⟨p,List.mem_finRange _,by simp only [hit,Option.bind_some,least,if_true]⟩,sub⟩

end EulerianLE.GammaReport

namespace EulerianLE.GammaCut
open CheckProbe CheckCycles CheckOrient CheckMerge GammaReport
variable {d : ℕ} {M W : Pairs d}

def Escapes (M W : Pairs d) := ∀ p, ∃ q, Connected M W p q ∧ q ∉ ends W

theorem touches {p} (h : p ∈ ends M) : ∃ q, Edge M p q := by
  obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp h
  simp at hp; rcases hp with rfl|rfl
  · exact ⟨a.2,Or.inl (by simpa using ha)⟩
  · exact ⟨a.1,Or.inr (by simpa using ha)⟩

/-- A component with no free W endpoint must occur in the cycle list. -/
theorem escape (hp : IsPairing M) (nw : (ends W).Nodup) (p : Fin d)
    (out : ∀ vs ∈ gammaCycles M W, p ∉ vs) : ∃ q, Connected M W p q ∧ q ∉ ends W := by
  classical
  by_contra! all
  let K := Finset.univ.filter fun q => Connected M W p q
  have mem (q) : q ∈ K ↔ Connected M W p q := by simp [K]
  have km : Covers M K := by
    intro q hq
    obtain ⟨r,e⟩ := touches (M := M) (hp.mem_iff.mpr (List.mem_finRange q))
    exact ⟨r,(mem _).mpr (((mem _).mp hq).trans (.matchEdge e)),e⟩
  have kw : Covers W K := by
    intro q hq; have path := (mem _).mp hq
    obtain ⟨r,e⟩ := touches (all q path)
    exact ⟨r,(mem _).mpr (path.trans (.arc e)),e⟩
  have nm := hp.nodup_iff.mpr (List.nodup_finRange _)
  obtain ⟨A,ma,sub⟩ := reportIn nm nw ⟨p,(mem _).mpr (.refl _)⟩ km kw
  obtain ⟨s,q,hq⟩ := supportOfMem ma
  exact out A ma ((closed nm nw s ((mem _).mp (sub q hq))).mpr hq)

private theorem outside (hp : IsPairing M) (nw : (ends W).Nodup) {A} (s : Support M W A)
    (free : ∃ p, p ∉ ends W) : ∃ b ∈ M, firstPairWith M (fun i => decide (i ∉ A)) = some b ∧ b.1 ∉ A ∧ b.2 ∉ A := by
  obtain ⟨p,un⟩ := free
  have out : p ∉ A := by intro h; obtain ⟨q,_,e⟩ := s.probed p h; exact un (leftIn e)
  have nm := hp.nodup_iff.mpr (List.nodup_finRange _)
  obtain ⟨q,e⟩ := touches (M := M) (hp.mem_iff.mpr (List.mem_finRange p))
  have oq : q ∉ A := mt (closed nm nw s (.matchEdge e)).mpr out
  have ex : ∃ b ∈ M, b.1 ∉ A := by rcases e with e | e; exact ⟨_,e,out⟩; exact ⟨_,e,oq⟩
  obtain ⟨b,hb,no⟩ := ex
  let pred := fun i => decide (i ∉ A) && M.any (fun a => decide (a.1 = i))
  cases hit : (List.finRange d).find? pred with
  | none =>
    have h := List.find?_eq_none.mp hit b.1 (List.mem_finRange _)
    have any : M.any (fun a => decide (a.1 = b.1)) := List.any_eq_true.mpr ⟨b,hb,by simp⟩
    simp [pred,no,any] at h
  | some i =>
    have h := List.find?_some hit
    simp only [pred,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at h
    cases sel : M.find? (fun a => decide (a.1 = i)) with
    | none => obtain ⟨w,hw,e⟩ := h.2; have bad := List.find?_eq_none.mp sel w hw; simp [e] at bad
    | some a =>
      have ha := List.mem_of_find?_eq_some sel
      have eq : a.1 = i := by simpa using List.find?_some sel
      have noA : a.1 ∉ A := eq ▸ h.1
      refine ⟨a,ha,?_,noA,?_⟩
      · unfold firstPairWith; change ((List.finRange d).find? pred).bind _ = _; simp [hit,sel]
      · exact mt (closed nm nw s (.matchEdge (Or.inl (by simpa using ha)))).mpr noA

/-- Only the edge on the cycle needs a bypass. The other edge reconnects
through that bypass and the two new edges, even if it lay on a path. -/
private theorem attach (hp : IsPairing M) (nw : (ends W).Nodup) {A} (only : gammaCycles M W = [A])
    {a b : Fin d × Fin d} (ha : a ∈ M) (a1 : a.1 ∈ A) (a2 : a.2 ∈ A) (b1 : b.1 ∉ A) (b2 : b.2 ∉ A) :
    Escapes (splice M a b) W := by
  have nm := hp.nodup_iff.mpr (List.nodup_finRange _)
  have sa := (supportOfMem (M := M) (W := W) (vs := A) (by simp [only])).1
  let R := (M.erase a).erase b
  let N := splice M a b
  have extend {p q} (c : Connected R W p q) : Connected N W p q := by
    apply liftConnected _ c; intro e he; apply Connected.matchEdge; left; exact List.mem_append_left _ he
  have first := extend (reconnect sa nm nw a b ha a1 a2 b1 b2)
  have cross : Connected N W a.1 b.2 := .matchEdge (Or.inl (by simp [N,splice]))
  have other : Connected N W b.1 a.2 := .matchEdge (Or.inl (by simp [N,splice]))
  have second := other.trans (first.symm.trans cross)
  have liftOld {p q} (c : Connected M W p q) : Connected N W p q := by
    apply liftConnected _ c; intro e he
    by_cases ea : e = a
    · subst e; exact first
    by_cases eb : e = b
    · subst e; exact second
    apply extend; apply Connected.matchEdge; left
    exact (List.mem_erase_of_ne eb).mpr ((List.mem_erase_of_ne ea).mpr (by simpa using he))
  intro p
  have reaches : ∃ q, Connected N W p q ∧ q ∉ A := by
    by_cases inside : p ∈ A
    · exact ⟨_,(liftOld (sa.inside p inside a.1 a1)).trans cross,b2⟩
    · exact ⟨p,.refl _,inside⟩
  obtain ⟨q,hq,no⟩ := reaches
  obtain ⟨z,hz,free⟩ := escape hp nw q (by simp [only,no])
  exact ⟨z,hq.trans (liftOld hz),free⟩

theorem final (s : Store d) (hp : IsPairing s.pi) (nw : (ends s.W).Nodup)
    (stop : twoCycles s = false) (free : ∃ p, p ∉ ends s.W) :
    IsPairing (finalSplice s).pi ∧ Escapes (finalSplice s).pi s.W ∧
    finalSplice s = {s with pi := (finalSplice s).pi} := by
  cases h : gammaCycles s.pi s.W with
  | nil => simp only [finalSplice,h]; exact ⟨hp,fun p => escape hp nw p (by simp [h]),trivial⟩
  | cons A rest =>
    cases rest with
    | cons B more => simp [twoCycles,h] at stop
    | nil =>
      have ma : A ∈ gammaCycles s.pi s.W := by simp [h]
      obtain ⟨a,ha,ea,a1,a2⟩ := CheckMerge.choose (hp.nodup_iff.mpr (List.nodup_finRange _)) ma
      obtain ⟨b,hb,eb,b1,b2⟩ := outside hp nw (supportOfMem ma).1 free
      have ne : a ≠ b := by rintro rfl; contradiction
      simp only [finalSplice,h,ea,eb]
      exact ⟨splicePairing hp ha hb ne,attach hp nw h ha a1 a2 b1 b2,trivial⟩

end EulerianLE.GammaCut

namespace EulerianLE.GammaLift
open CheckProbe CheckCycles GammaCut TrailTransfer
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x y : ∀ u, CIO G u}
    {pp qq : ∀ u, Pairs (G.deg u)}

def Away (ids : G.V → ℕ) (r : ℕ) (pp qq : ∀ u, Pairs (G.deg u)) :=
  ∀ v, ids v + 1 ≠ r → qq v = pp v

def Reaches (ids : G.V → ℕ) (r : ℕ) (qq : ∀ u, Pairs (G.deg u)) (p : G.Port) :=
  ∃ q, SameCircuit qq p q ∧ r ≤ ids q.1

private theorem along {p q : G.Port} (h : SameCircuit qq p q) :
    Reaches ids r qq p ↔ Reaches ids r qq q := by
  constructor
  · rintro ⟨z,c,k⟩; exact ⟨z,.trans _ _ _ (.symm _ _ h) c,k⟩
  · rintro ⟨z,c,k⟩; exact ⟨z,.trans _ _ _ h c,k⟩

private theorem oldPair (away : Away ids r pp qq) (p : G.Port) (h : ids p.1 + 1 ≠ r) :
    SameCircuit qq p (partner pp p) := by
  apply Relation.EqvGen.rel; right; unfold partner; rw [away p.1 h]

theorem trail (away : Away ids r pp qq) {p q} (hit : succPort ids r pp p = some q) :
    SameCircuit qq p q := by
  have path : Route pp (fun v => decide (NonRelay G ids r v)) p q (relayTrail ids r pp p).1 :=
    route (Prod.ext rfl hit : relayTrail ids r pp p = ((relayTrail ids r pp p).1,some q))
  clear hit
  generalize (relayTrail ids r pp p).1 = ys at path
  induction path with
  | edge p => exact .rel _ _ (Or.inl rfl)
  | @relay p q z zs link relay _ ih =>
    have ne : ids z.1 + 1 ≠ r := fun h => Bool.false_ne_true (relay.symm.trans (decide_eq_true (show NonRelay G ids r z.1 from h.ge)))
    exact .trans _ _ _ (.rel _ _ (Or.inl link.symm)) (.trans _ _ _ (oldPair away z ne) ih)

end EulerianLE.GammaLift

namespace EulerianLE.ProbeClock
open PairFrame CheckProbe ProbeSignal ProbeMark
variable {d : ℕ} {x : ChunkIO d} {f : PC x} {t : ℕ} {c : Env d} {m : Fin d → Fin d}

theorem retained {c : Env d} {t : ℕ} (clk : Clock f) (signals : Signals m f) (inv : Function.Involutive m)
    (ledger : Ledger c.store c.sig c.rho) (ok : Correct m c.store) {k : C d} (a : At f t c [.code (loop k)]) :
    ∃ u w, At f u w [.code k] ∧ w.store.probeDone = true ∧ Correct m w.store ∧
      Ledger w.store w.sig w.rho ∧ w.store.pi = c.store.pi ∧ w.store.result = c.store.result ∧ ∀ p, w.store.pcls p ≠ .unclassified := by
  cases pick : firstUnclassified c.store with
  | none =>
    have exit : At f (t+1) c [.code (.set tagDone k)] := tau clk a (by simp [RunState.step,bstep,loop,pick]) rfl rfl
    let w := {c with store := tagDone c.store}
    refine ⟨t+2,w,tau clk exit rfl rfl rfl,rfl,⟨ok.fresh,ok.known,ok.arcs⟩,
      ⟨ledger.balanced,ledger.disjoint,ledger.classified,ledger.sent,ledger.consumed⟩,rfl,rfl,?_⟩
    intro p; have no := List.find?_eq_none.mp pick p (List.mem_finRange p)
    simpa [w,tagDone] using no
  | some i =>
    have hi : c.store.pcls i = .unclassified := by simpa using List.find?_some pick
    obtain ⟨u,w,next,store,led⟩ := two clk signals inv ledger ok pick a
    have correct : Correct m w.store := store.symm ▸ ProbeMark.step inv ok i hi
    have less : (unclassifiedSet w.store).card < (unclassifiedSet c.store).card := by rw [store]; exact decreases _ _ _ hi
    obtain ⟨v,z,a',yes,ok',l,p,r,tot⟩ := retained clk signals inv led correct next
    refine ⟨v,z,a',yes,ok',l,?_,?_,tot⟩
    · rw [p,store]; unfold mark; split <;> rfl
    · rw [r,store]; unfold mark; split <;> rfl
termination_by (unclassifiedSet c.store).card

end EulerianLE.ProbeClock

namespace EulerianLE.ProbeClock
open PairFrame CheckProbe ProbeSignal ProbeMark GammaCut
variable {d : ℕ} {x : ChunkIO d} {f : PC x} {t : ℕ} {c : Env d} {m : Fin d → Fin d}

private def testLocal (d : ℕ) : C d := .get fun c => if c.store.cll then
    cglB (.get fun c' => if c'.store.cgl then .set (fun s => {s with result := .leader}) .halt else .done)
  else .done
private def cllSet (d : ℕ) : C d := .set (fun s => {s with cll := !anyCounting s}) (testLocal d)
private def closePath (d : ℕ) : C d := .get fun c =>
  if anyCounting c.store then rebalanceB (.set finalSplice (cllSet d)) else cllSet d
private def mergeLoop (d : ℕ) : C d :=
  .loop (fun ctx => twoCycles ctx.store) (.set mergeStep .done) (closePath d)

private theorem mergeRun (clk : Clock f) {s z : Store d} {σ ρ} (path : CheckMerge.MergesTo s z)
    (a : At f t ⟨s,σ,ρ⟩ [.code (mergeLoop d)]) :
    ∃ u, At f u ⟨z,σ,ρ⟩ [.code (closePath d)] := by
  induction path generalizing t with
  | done no => exact ⟨t+1,tau clk a (by simp [RunState.step,bstep,mergeLoop,no]) rfl rfl⟩
  | @pass s z go _ ih =>
    have b : At f (t+1) ⟨s,σ,ρ⟩ [.code (.set mergeStep .done),.code (mergeLoop d)] :=
      tau clk a (by simp [RunState.step,bstep,mergeLoop,go]) rfl rfl
    have c : At f (t+2) ⟨mergeStep s,σ,ρ⟩ [.code .done,.code (mergeLoop d)] := tau clk b rfl rfl rfl
    exact ih (t := t+3) (tau clk c rfl rfl rfl)

end EulerianLE.ProbeClock

namespace EulerianLE.RelayCover
open TrailTransfer
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {pp : ∀ v, Pairs (G.deg v)}

def Inside (pp : ∀ v, Pairs (G.deg v)) (ys : List G.Port) (z : G.Port) :=
  ∃ y ∈ ys, z = y ∨ z = partner pp y

def Covered (ids : G.V → ℕ) (r : ℕ) (pp : ∀ v, Pairs (G.deg v)) (z : G.Port) :=
  NonRelay G ids r z.1 ∨ ∃ p : G.Port, NonRelay G ids r p.1 ∧ Inside pp (relayTrail ids r pp p).1 z

private theorem across {nr : G.V → Bool} {p q ys} (path : Route pp nr p q ys) :
    (G.link p = q ∨ Inside pp ys (G.link p)) ∧
    ∀ z, Inside pp ys z → G.link z = p ∨ G.link z = q ∨ Inside pp ys (G.link z) := by
  induction path with
  | edge p => exact ⟨Or.inl rfl,by simp [Inside]⟩
  | @relay p q y ys eq _ _ ih =>
    have lift {z} (h : Inside pp ys z) : Inside pp (y::ys) z := by
      obtain ⟨v,hv,e⟩ := h; exact ⟨v,List.mem_cons_of_mem _ hv,e⟩
    refine ⟨Or.inr ⟨y,List.mem_cons_self,Or.inl eq⟩,?_⟩
    rintro z ⟨v,hv,caseV⟩
    rcases List.mem_cons.mp hv with rfl|mem
    · rcases caseV with rfl|rfl
      · left; rw [←eq,G.link_involutive]
      · exact Or.inr (ih.1.imp_right lift)
    · rcases ih.2 z ⟨v,mem,caseV⟩ with first|last|inner
      · exact Or.inr (Or.inr ⟨y,List.mem_cons_self,Or.inr first⟩)
      · exact Or.inr (Or.inl last)
      · exact Or.inr (Or.inr (lift inner))

theorem cover {x : ∀ v, CIO G v} (hx : ValidConfig G ids r x) (z : G.Port) : Covered ids r (pairsOf G x) z := by
  let pp := pairsOf G x
  have hp : ∀ v, IsPairing (pp v) := hx.1
  let good := Covered ids r pp
  have pair (p) (h : good p) : good (partner pp p) := by
    rcases h with nr|⟨q,nr,y,hy,e⟩
    · left; unfold partner; split <;> exact nr
    · right; refine ⟨q,nr,y,hy,?_⟩
      rcases e with rfl|rfl; exact Or.inr rfl; exact Or.inl (TrailMate.mate hp _).2
  have cross (z) (h : good z) : good (G.link z) := by
    obtain ⟨p,nr,start⟩ : ∃ p : G.Port, NonRelay G ids r p.1 ∧ (z = p ∨ Inside pp (relayTrail ids r pp p).1 z) := by
      rcases h with nr|⟨p,nr,h⟩; exact ⟨z,nr,Or.inl rfl⟩; exact ⟨p,nr,Or.inr h⟩
    obtain ⟨q,hit,last,_⟩ := TrailMate.successor hp p nr
    have path : Route pp (fun v => decide (NonRelay G ids r v)) p q (relayTrail ids r pp p).1 :=
      route (Prod.ext rfl hit : relayTrail ids r pp p = ((relayTrail ids r pp p).1,some q))
    have step : G.link z = p ∨ G.link z = q ∨ Inside pp (relayTrail ids r pp p).1 (G.link z) := by
      rcases start with rfl|inside; exact Or.inr (across path).1; exact (across path).2 z inside
    rcases step with e|e|inside
    · rw [e]; exact Or.inl nr
    · rw [e]; exact Or.inl last
    · exact Or.inr ⟨p,nr,inside⟩
  have shift {a b} (c : SameCircuit pp a b) : good a ↔ good b := by
    induction c with
    | refl => rfl
    | rel p q e =>
      rcases e with rfl|rfl
      · exact ⟨cross _,fun h => G.link_involutive p ▸ cross _ h⟩
      · exact ⟨pair _,fun h => (TrailMate.mate hp p).2 ▸ pair _ h⟩
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h k => exact h.trans k
  obtain ⟨q,conn,nr⟩ := hx.2.1 z
  exact (shift conn).mpr (Or.inl nr)

end EulerianLE.RelayCover

namespace EulerianLE.CounterResponse
open ChunkParallel PairEvaluation
variable {d : ℕ} {x : ChunkIO d} {c z : LConfig (Prog x)}

private def OutputOK (x : ChunkIO d) (c : LConfig (Prog x)) : Prop :=
  match c.status with
  | .asleep => True
  | .running st => (st : RunState d (Store d)).ctx.store = Store.fresh x
  | .completed o => o = x

private theorem frame {ctx bs ls}
    (hs : c.status = .running ⟨ctx,[.code .done],some bs⟩) (tr : Tracks bs ls) (ok : OutputOK x c)
    (step : c.opStep = some z) : OutputOK x z := by
  let st : (Prog x).State := ⟨ctx,[.code .done],some bs⟩
  have instr : Dispatch ctx [.code .done] bs PairParallel.Out ((Prog x).step st) := dispatch ..
  change c.status = .running st at hs
  simp only [OutputOK,hs,st] at ok
  simp only [LConfig.opStep,hs] at step
  generalize hi : (Prog x).step st = ins at instr step
  cases instr with
  | join => cases Option.some.inj step; exact ok
  | halt j hp =>
    obtain ⟨i,_,hh⟩ := picked tr hp; cases hl : ls i <;> simp [hl,stk,bstep,takeN,BStep.sendAt] at hh
  | tau j c' s hp | send j _ c' s hp =>
    obtain ⟨i,_,hh⟩ := picked tr hp
    cases hl : ls i <;> simp [hl,stk,bstep,takeN,BStep.sendAt] at hh
    all_goals
      simp only [Option.some.injEq] at step; subst z; simp only [OutputOK]
      first | rw [← hh.2.1]; exact ok | rw [← hh.1]; exact ok
  | test gs sc _ success =>
    cases hf : fireFrom c.queue gs 0 with
    | none => simp [hf] at step
    | some v =>
      obtain ⟨n,g,p⟩ := v; obtain ⟨_,j,f,hp,hsc⟩ := success _ _ _ _ hf
      obtain ⟨i,_,hh⟩ := picked tr hp
      have same : (f p).1.store = ctx.store := by
        cases hl : ls i <;> simp [hl,stk,bstep,takeN,BStep.sendAt] at hh
        all_goals obtain ⟨rfl,rfl⟩ := hh; rfl
      cases ht : g.take <;> simp [hf,ht] at step <;> subst z <;> simp only [OutputOK,hsc,same,ok]

private theorem keep (inv : Shape x c) (ok : OutputOK x c) (step : LStep _ c z) : OutputOK x z := by
  cases step with
  | wake => rfl
  | deliver => exact ok
  | op _ op =>
    cases inv with
    | asleep hs _ | completed _ hs _ => simp [LConfig.opStep,hs] at op
    | par _ _ _ hs tr _ => exact frame hs tr ok op
    | start hs _ | reset _ hs _ | spawn _ hs _ | join _ hs _ | finish _ hs _ =>
      simp only [OutputOK,hs] at ok
      rw [LConfig.opStep,hs] at op; change some _ = some z at op; symm at op; cases Option.some.inj op
      first | rfl | exact ok | change (_,_) = x; simp [ok,Store.fresh]

private inductive Ended (x : ChunkIO d) (c : LConfig (Prog x)) : Prop where
  | joined (ctx) (hs : c.status = .running ⟨ctx,[.code .done],none⟩)
  | empty (ctx) (hs : c.status = .running ⟨ctx,[],none⟩)
  | done (o) (hs : c.status = .completed o)

private theorem endRun {f : Hist (Prog x)} (ex : Execution f) {t a}
    (last : Ended x (f t a)) (ok : OutputOK x (f t a)) : ∃ u b, (f u b).status = .completed x := by
  have finish (t a ctx) (hs : (f t a).status = .running ⟨ctx,[],none⟩) (same : ctx.store = Store.fresh x) :
      ∃ u b, (f u b).status = .completed x := by
    obtain ⟨b,step⟩ := ex.go t a (by rw [LConfig.enabled,hs]; rfl)
    rw [LConfig.opStep,hs] at step; change some _ = some _ at step
    refine ⟨t+1,b,?_⟩; rw [← Option.some.inj step]
    change Status.completed (ctx.store.result,ctx.store.pi) = _; rw [same]; rfl
  cases last with
  | joined ctx hs =>
    obtain ⟨b,step⟩ := ex.go t a (by rw [LConfig.enabled,hs]; rfl)
    rw [LConfig.opStep,hs] at step; change some _ = some _ at step
    exact finish (t+1) b ctx (by rw [← Option.some.inj step]) (by simpa only [OutputOK,hs] using ok)
  | empty ctx hs => exact finish t a ctx hs (by simpa only [OutputOK,hs] using ok)
  | done o hs => simp only [OutputOK,hs] at ok; exact ⟨t,a,by rw [hs,ok]⟩

private theorem disabledPar {ctx bs ls}
    (hs : c.status = .running ⟨ctx,[.code .done],some bs⟩) (tr : Tracks bs ls) (ct : Counters c ls)
    (off : c.enabled = false) :
    (∀ i, 0 < c.sent i) ∧ ¬ ∀ i, 2 ≤ c.queue i + c.consumed i := by
  simp only [LConfig.enabled,hs] at off
  cases ins : (Prog x).step ⟨ctx,[.code .done],some bs⟩ <;> rw [ins] at off <;> try contradiction
  rename_i gs fl sc
  change RunState.step PairParallel.Out ⟨ctx,[.code .done],some bs⟩ = .test gs fl sc at ins
  constructor
  · intro i; rw [(ct i).1]; by_contra! h
    have zero : ls i = .send₀ := by cases l : ls i <;> simp_all [ns]
    have active : bstep ctx (stk i (ls i)) ≠ .finished := by simp [zero,stk,bstep,BStep.sendAt]
    obtain ⟨g,f,eq,_⟩ := testCovers ins (show Pick ctx bs i.val (bstep ctx (stk i (ls i))) from ⟨_,tr.pos i,rfl⟩) active
    simp [zero,stk,bstep,BStep.sendAt] at eq
  · intro full
    obtain ⟨g,mem,j,f,pick⟩ := BranchProgress.waiting _ _ _ _ ins
    obtain ⟨i,_,e⟩ := picked tr pick
    obtain ⟨ports,need,_,_,_,_,_,_⟩ := testLine _ _ _ e
    have less : c.consumed i < 2 := by
      rw [(ct i).2.1]; cases l : ls i <;> simp [l,stk,bstep,takeN,nc] at e ⊢
    have hit := readyGuard g mem c.queue i (by simp [ports]) (by rw [need]; have := full i; omega) 0
    cases he : fireFrom c.queue gs 0 with
    | none => contradiction
    | some _ => simp [he] at off

end EulerianLE.CounterResponse

namespace EulerianLE.CounterResponse
open PairEvaluation
variable {d : ℕ}

structure Extra (x : ChunkIO d) {P : NodeProg d (ChunkIO d)} (f : Hist P) : Prop where
  first : ∃ t, ∀ i, 0 < (f t 0).sent i
  returns : (∃ t, ∀ u, t ≤ u → ∀ i, 2 ≤ (f u 0).queue i + (f u 0).consumed i) →
    ∃ t a, (f t a).status = .completed x

theorem extra {x : ChunkIO d} {P : NodeProg d (ChunkIO d)} {f : Hist P}
    (ex : Execution f) (same : ∀ t a, (f t a).status = (f t 0).status) (kind : P = Prog x) : Extra x f := by
  subst P
  have reached (t) : ∃ a, Shape x (f t a) ∧ OutputOK x (f t a) := by
    induction t with
    | zero => refine ⟨fun _ => 0,?_⟩; rw [ex.init]; exact ⟨.asleep _ rfl (fun _ => ⟨rfl,rfl,rfl⟩),trivial⟩
    | succ t ih =>
      obtain ⟨a,h,ok⟩ := ih; obtain ⟨b,e|step⟩ := ex.next t a
      · exact ⟨b,by rw [e]; exact ⟨h,ok⟩⟩
      · exact ⟨b,stable h step,keep h ok step⟩
  have sound (t a) : OutputOK x (f t a) := by
    obtain ⟨b,_,ok⟩ := reached t
    unfold OutputOK at ok ⊢; rw [same t b] at ok; rw [same t a]; exact ok
  let good (t : ℕ) := (∀ i, 0 < (f t 0).sent i) ∧
    ((∀ i, 2 ≤ (f t 0).queue i + (f t 0).consumed i) → ∃ u b, (f u b).status = .completed x)
  have finished (t a) (ct : Counters (x := x) (f t a) (fun _ => .exit)) (last : Ended x (f t a)) : good t := by
    refine ⟨?_,fun _ => endRun ex last (sound t a)⟩
    intro i; rw [← (ex.vals t a).1,(ct i).1]; exact Nat.zero_lt_succ _
  have loop (m : ℕ) (t a ctx bs ls) (eq : remaining ls = m)
      (hs : (f t a).status = .running ⟨ctx,[.code .done],some bs⟩) (tr : Tracks bs ls) (ct : Counters (x := x) (f t a) ls) :
      ∃ u, t ≤ u ∧ good u := by
    induction m using Nat.strong_induction_on generalizing t a ctx bs ls with
    | h m ih =>
      cases en : (f t a).enabled with
      | false =>
        refine ⟨t,le_rfl,?_⟩; obtain ⟨s,r,q⟩ := ex.vals t a
        obtain ⟨pos,missing⟩ := disabledPar hs tr ct en
        rw [s] at pos; rw [r,q] at missing
        exact ⟨pos,fun h => (missing h).elim⟩
      | true =>
        obtain ⟨b,step⟩ := ex.go t a en
        cases parStep hs tr ct step with
        | joined ctx' hs' ct' => exact ⟨t+1,by omega,finished _ _ ct' (.joined ctx' hs')⟩
        | parallel ctx' bs' ls' hs' tr' lt ct' =>
          obtain ⟨u,le,h⟩ := ih (remaining ls') (by omega) (t+1) b ctx' bs' ls' rfl hs' tr' ct'
          exact ⟨u,by omega,h⟩
  have spawned (v a ctx) (hs : (f v a).status = .running ⟨ctx,[.code (fork d)],none⟩)
      (ct : Counters (x := x) (f v a) (fun _ => .send₀)) : ∃ u, v ≤ u ∧ good u := by
    obtain ⟨b,step⟩ := ex.go v a (by rw [LConfig.enabled,hs]; rfl)
    rw [LConfig.opStep,hs] at step; change some _ = some _ at step
    have eq := Option.some.inj step
    obtain ⟨u,vu,ok⟩ := loop _ (v+1) b ctx _ _ rfl (by rw [← eq]) initialTracks (by rw [← eq]; exact ct)
    exact ⟨u,by omega,ok⟩
  have reset (v a ctx) (hs : (f v a).status = .running ⟨ctx,[.code (.resetCounters (fork d))],none⟩)
      (ct : Counters (x := x) (f v a) (fun _ => .send₀)) : ∃ u, v ≤ u ∧ good u := by
    obtain ⟨b,step⟩ := ex.go v a (by rw [LConfig.enabled,hs]; rfl)
    rw [LConfig.opStep,hs] at step; change some _ = some _ at step
    have eq := Option.some.inj step
    have next : ∃ z, (f (v+1) b).status = .running ⟨z,[.code (fork d)],none⟩ := by rw [← eq]; exact ⟨_,rfl⟩
    obtain ⟨z,hz⟩ := next
    obtain ⟨u,vu,ok⟩ := spawned (v+1) b z hz (by rw [← eq]; exact ct)
    exact ⟨u,by omega,ok⟩
  have eventually (t) : ∃ u, t ≤ u ∧ good u := by
    obtain ⟨w,awake⟩ := ex.awake
    suffices ∀ v a, t ≤ v → (f v a).status ≠ .asleep → Shape x (f v a) → ∃ u, t ≤ u ∧ good u by
      obtain ⟨a,h,_⟩ := reached (max t w); exact this _ _ (le_max_left _ _) (awake _ (le_max_right _ _) _) h
    intro v a le hw h
    cases h with
    | asleep hs _ => contradiction
    | join ctx hs ct => exact ⟨v,le,finished _ _ ct (.joined ctx hs)⟩
    | finish ctx hs ct => exact ⟨v,le,finished _ _ ct (.empty ctx hs)⟩
    | completed o hs ct => exact ⟨v,le,finished _ _ ct (.done o hs)⟩
    | par ctx bs ls hs tr ct =>
      obtain ⟨u,vu,ok⟩ := loop _ v a ctx bs ls rfl hs tr ct; exact ⟨u,le.trans vu,ok⟩
    | spawn ctx hs ct =>
      obtain ⟨u,vu,ok⟩ := spawned v a ctx hs ct; exact ⟨u,le.trans vu,ok⟩
    | reset ctx hs ct =>
      obtain ⟨u,vu,ok⟩ := reset v a ctx hs ct; exact ⟨u,le.trans vu,ok⟩
    | start hs ct =>
      obtain ⟨b,step⟩ := ex.go v a (by rw [LConfig.enabled,hs]; rfl)
      rw [LConfig.opStep,hs] at step; change some _ = some _ at step
      have eq := Option.some.inj step
      have next : ∃ z, (f (v+1) b).status = .running ⟨z,[.code (.resetCounters (fork d))],none⟩ := by
        rw [← eq]; exact ⟨_,rfl⟩
      obtain ⟨z,hz⟩ := next
      obtain ⟨u,vu,ok⟩ := reset (v+1) b z hz (by rw [← eq]; exact ct)
      exact ⟨u,by omega,ok⟩
  constructor
  · obtain ⟨u,_,yes,_⟩ := eventually 0; exact ⟨u,yes⟩
  · rintro ⟨t,full⟩; obtain ⟨u,le,_,out⟩ := eventually t; exact out (full u le)

end EulerianLE.CounterResponse

namespace EulerianLE.GammaRing
open CheckProbe CheckCycles CheckMerge GammaReport GammaCut
variable {d : ℕ} {M W : Pairs d}

/-- When every port has an arc, no component can escape the cycle list. -/
theorem reportedAt (hp : IsPairing M) (nw : (ends W).Nodup) (total : ∀ i, i ∈ ends W) (i : Fin d) :
    ∃ A ∈ gammaCycles M W, i ∈ A := by
  by_contra! no
  obtain ⟨q,_,free⟩ := escape hp nw i no
  exact free (total q)

def RightWay (W : Pairs d) (a : Fin d × Fin d) := a.1 ∈ W.map Prod.snd ∧ a.2 ∈ W.map Prod.fst

theorem orient (s : Store d) (hp : IsPairing s.pi) (nw : (ends s.W).Nodup) (total : ∀ i, i ∈ ends s.W) :
    ∀ a ∈ (orientAll s).pi, RightWay s.W a := by
  intro a ha; by_contra bad
  have previous (M : Pairs d) (vs : List (Fin d)) (h : a ∈ orientCycle M s.W vs) : a ∈ M ∧ a.1 ∉ vs := by
    let parts := s.W.filter fun p => decide (p.1 ∈ vs ∧ p.2 ∈ vs)
    let arcs := parts.mergeSort lexLe
    have orig {p} (mem : p ∈ arcs) : p ∈ s.W :=
      (List.mem_filter.mp ((List.mergeSort_perm parts lexLe).mem_iff.mp mem)).1
    rcases List.mem_append.mp h with left|right
    · obtain ⟨mem,ok⟩ := List.mem_filter.mp left
      exact ⟨mem,(of_decide_eq_true ok).1⟩
    · obtain ⟨⟨b,c⟩,mem,eq⟩ := List.mem_map.mp right
      have rot := CheckOrient.rotate arcs
      have lt := rot.length_eq
      have hb : b ∈ s.W := by
        apply orig; rw [← List.map_fst_zip (le_of_eq lt.symm)]
        exact List.mem_map.mpr ⟨(b,c),mem,rfl⟩
      have hc : c ∈ s.W := by
        apply orig; apply rot.mem_iff.mp; rw [← List.map_snd_zip (le_of_eq lt)]
        exact List.mem_map.mpr ⟨(b,c),mem,rfl⟩
      apply False.elim; apply bad; rw [←eq]
      exact ⟨List.mem_map.mpr ⟨b,hb,rfl⟩,List.mem_map.mpr ⟨c,hc,rfl⟩⟩
  have untouched (cycles : List (List (Fin d))) (M : Pairs d)
      (mem : a ∈ cycles.foldl (fun m v => orientCycle m s.W v) M) : a ∈ M ∧ ∀ A ∈ cycles, a.1 ∉ A := by
    induction cycles generalizing M with
    | nil => exact ⟨mem,by simp⟩
    | cons v rest ih =>
      obtain ⟨inNew,avoid⟩ := ih (orientCycle M s.W v) mem
      obtain ⟨inOld,away⟩ := previous _ _ inNew
      exact ⟨inOld,by simpa using And.intro away avoid⟩
  obtain ⟨A,hA,ma⟩ := reportedAt hp nw total a.1
  exact (untouched (gammaCycles s.pi s.W) s.pi ha).2 A hA ma

theorem maintain (s : Store d) (h : ∀ a ∈ s.pi, RightWay s.W a) (a) (ha : a ∈ (mergeStep s).pi) : RightWay s.W a := by
  unfold mergeStep at ha
  cases e : gammaCycles s.pi s.W with
  | nil => rw [e] at ha; exact h _ ha
  | cons A rest =>
    cases rest with
    | nil => rw [e] at ha; exact h _ ha
    | cons B rest =>
      have pick (P : Fin d → Bool) {b} (hit : firstPairWith s.pi P = some b) : b ∈ s.pi := by
        unfold firstPairWith at hit
        obtain ⟨i,_,eq⟩ := Option.bind_eq_some_iff.mp hit
        exact List.mem_of_find?_eq_some eq
      rw [e] at ha; dsimp only at ha
      cases l : firstPairWith s.pi (fun i => decide (i ∈ A)) with
      | none => rw [l] at ha; exact h _ ha
      | some b =>
        cases r : firstPairWith s.pi (fun i => decide (i ∈ B)) with
        | none => rw [l,r] at ha; exact h _ ha
        | some c =>
          rw [l,r] at ha
          have hb := h _ (pick _ l); have hc := h _ (pick _ r)
          rcases List.mem_append.mp ha with old|fresh
          · exact h _ (List.mem_of_mem_erase (List.mem_of_mem_erase old))
          · simp at fresh; rcases fresh with rfl|rfl
            · exact ⟨hb.1,hc.2⟩
            · exact ⟨hc.1,hb.2⟩

theorem connected (s : Store d) (hp : IsPairing s.pi) (nw : (ends s.W).Nodup) (total : ∀ i, i ∈ ends s.W)
    (stop : twoCycles s = false) (i j) : Connected s.pi s.W i j := by
  obtain ⟨A,hA,ma⟩ := reportedAt hp nw total i
  obtain ⟨B,hB,mb⟩ := reportedAt hp nw total j
  have eq : A = B := by
    cases e : gammaCycles s.pi s.W with
    | nil => simp [e] at hA
    | cons X rest =>
      cases rest with
      | nil => simp [e] at hA hB; exact hA.trans hB.symm
      | cons => simp [twoCycles,e] at stop
  subst B; exact (supportOfMem hA).1.inside _ ma _ mb

end EulerianLE.GammaRing

namespace EulerianLE.FullTrail
open TrailTransfer
variable {G : Network} {O : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (O v)} {tag : Tag P}
    (ρ : Run P tag) {p q : G.Port} {pp : ∀ v, Pairs (G.deg v)} {nr : G.V → Bool} {ys : List G.Port}

/-- Equality across both endpoint cuts forces equality at every intervening
cut. This uses only the instantaneous part of the trail law. -/
theorem tight (path : Route pp nr p q ys) (t : ℕ) (fwd : ForwardsAway ρ pp ys t)
    (there : C ρ q t = S ρ p t) (back : C ρ p t = S ρ q t) :
    S ρ (G.link p) t = C ρ p t ∧ S ρ (G.link q) t = C ρ q t ∧
    ∀ z ∈ ys, let w := partner pp z;
      C ρ z t = S ρ p t ∧ S ρ w t = S ρ p t ∧ C ρ w t = S ρ q t ∧ S ρ z t = S ρ q t ∧
      S ρ (G.link z) t = C ρ z t ∧ S ρ (G.link w) t = C ρ w t := by
  have wire (z : G.Port) : C ρ z t ≤ S ρ (G.link z) t := by
    have := PulseAccounting.ledger ρ t z; unfold C S; omega
  induction path with
  | edge p => exact ⟨back.symm,by rw [G.link_involutive,there],by simp⟩
  | @relay p q y ys link _ path ih =>
    have later : ForwardsAway ρ pp ys t := fun z hz => fwd z (List.mem_cons_of_mem _ hz)
    obtain ⟨left,right,_⟩ := cut ρ path t later
    obtain ⟨a,b⟩ := fwd y List.mem_cons_self
    have post := wire (partner pp y); have pre := wire y
    have rev : G.link y = p := by rw [←link,G.link_involutive]
    rw [rev] at pre
    have za := wire p; rw [link] at za
    have zb := wire q
    change S ρ (partner pp y) t ≤ C ρ y t at a
    change S ρ y t ≤ C ρ (partner pp y) t at b
    have fw : C ρ y t = S ρ p t := le_antisymm pre (there.ge.trans (zb.trans (left.trans a)))
    have sw := le_antisymm (a.trans pre) (there.ge.trans (zb.trans left))
    have bw : C ρ (partner pp y) t = S ρ q t := le_antisymm (post.trans right) (back.ge.trans (za.trans b))
    have sy := le_antisymm (b.trans (post.trans right)) (back.ge.trans za)
    obtain ⟨wireW,wireQ,inner⟩ := ih later (there.trans sw.symm) bw
    refine ⟨by rw [link,sy,back],wireQ,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|mem
    · exact ⟨fw,sw,bw,sy,by rw [rev,fw],wireW⟩
    · specialize inner z mem; rwa [sw] at inner

end EulerianLE.FullTrail

namespace EulerianLE.ProbeClock
open CheckProbe CheckCycles ProbeSignal PairFrame ProbeMark GammaRing
variable {d : ℕ} {x : ChunkIO d} {f : PC x} {m : Fin d → Fin d}

structure Circle (m : Fin d → Fin d) (c : Env d) : Prop where
  matching : IsPairing c.store.pi
  path : ∀ i j, Connected c.store.pi c.store.W i j
  pair : ∀ a ∈ c.store.pi, c.rho a.1 = 2 ∧ c.sig a.1 = 0 ∧ c.rho a.2 = 0 ∧ c.sig a.2 = 2
  arc : ∀ i j, (i,j) ∈ c.store.W → m i = j ∧ i ≠ j
  ends : ∀ i, c.sig (m i) = c.rho i ∧ c.rho (m i) = c.sig i ∧
    ((c.sig i = 2 ∧ c.rho i = 0) ∨ (c.sig i = 0 ∧ c.rho i = 2))

private theorem direction {s z : Store d} (path : CheckMerge.MergesTo s z)
    (ok : ∀ a ∈ s.pi, RightWay s.W a) : ∀ a ∈ z.pi, RightWay z.W a := by
  induction path with
  | done _ => exact ok
  | @pass s z _ _ ih =>
    apply ih; intro a ha
    have same : (mergeStep s).W = s.W := by
      unfold mergeStep; split <;> first | rfl | (split <;> rfl)
    rw [same]; exact maintain s ok a ha

private theorem ringAt {c : Env d} (inv : Function.Involutive m) (nofix : ∀ i, m i ≠ i)
    (l : Ledger c.store c.sig c.rho) (ok : Correct m c.store) (tot : ∀ p, c.store.pcls p ≠ .unclassified)
    (stop : twoCycles c.store = false) (hp : IsPairing c.store.pi) (oriented : ∀ a ∈ c.store.pi, RightWay c.store.W a) :
    Circle m c ∧ anyCounting c.store = false := by
  have nc (i) : c.store.pcls i ≠ .counting := mt (ok.known i (tot i)).1.mp (nofix i)
  have total (p) : p ∈ ends c.store.W := by
    rw [l.classified]; cases e : c.store.pcls p with
    | unclassified => exact (tot p e).elim
    | counting => exact (nc p e).elim
    | nonCounting => rfl
  have no : anyCounting c.store = false := by
    apply List.any_eq_false.mpr; intro i _; simp [nc i]
  have ready : firstUnclassified c.store = none := by
    apply List.find?_eq_none.mpr; intro i _; simp [tot i]
  have usage := twoUsed l ready no
  have left (p) (h : p ∈ c.store.W.map Prod.fst) : c.sig p = 2 ∧ c.rho p = 0 := by
    have eq : c.sig p = 2 := by simp [l.sent,h]
    exact ⟨eq,by have := usage p; omega⟩
  have right (p) (h : p ∈ c.store.W.map Prod.snd) : c.sig p = 0 ∧ c.rho p = 2 := by
    have eq : c.rho p = 2 := by simp [l.consumed,h]
    exact ⟨by have := usage p; omega,eq⟩
  refine ⟨⟨hp,connected _ hp l.disjoint total stop,?_,?_,?_⟩,no⟩
  · intro a ha; obtain ⟨j,i⟩ := oriented a ha
    exact ⟨(right _ j).2,(right _ j).1,(left _ i).2,(left _ i).1⟩
  · intro i j h; obtain ⟨e,a,b⟩ := (ok.arcs _ _).mp h; exact ⟨e,by rintro rfl; rw [a] at b; contradiction⟩
  · intro i
    obtain ⟨j,h|h⟩ := GammaCut.touches (total i)
    · have e := ((ok.arcs _ _).mp h).1
      obtain ⟨a,b⟩ := left i (List.mem_map.mpr ⟨_,h,rfl⟩)
      obtain ⟨g,k⟩ := right j (List.mem_map.mpr ⟨_,h,rfl⟩)
      rw [e]; exact ⟨g.trans b.symm,k.trans a.symm,Or.inl ⟨a,b⟩⟩
    · have e : m i = j := (congrArg m ((ok.arcs _ _).mp h).1.symm).trans (inv j)
      obtain ⟨a,b⟩ := right i (List.mem_map.mpr ⟨_,h,rfl⟩)
      obtain ⟨g,k⟩ := left j (List.mem_map.mpr ⟨_,h,rfl⟩)
      rw [e]; exact ⟨g.trans b.symm,k.trans a.symm,Or.inr ⟨a,b⟩⟩

abbrev globalCheck (d : ℕ) : Code d (Store d) := cglB (.get fun c =>
  if c.store.cgl then .set (fun s => {s with result := .leader}) .halt else .done)

theorem positive (clk : Clock f) (sig : Signals m f) (inv : Function.Involutive m)
    (nofix : ∀ i, m i ≠ i) (hp : IsPairing x.2) :
    ∃ u w, At f u w [.code (globalCheck d)] ∧ Circle m w ∧ w.store.result = x.1 := by
  obtain ⟨t,init⟩ := wake clk
  let c : Env d := ⟨Store.fresh x,fun _ => 0,fun _ => 0⟩
  let text := loop (afterText d)
  have a : At f (t+1) c [.code (.set (fun s => {s with W := []}) (.resetCounters text))] := tau clk init rfl rfl rfl
  have b : At f (t+2) c [.code (.resetCounters text)] := tau clk a rfl rfl rfl
  have ready : At f (t+3) c [.code (loop (afterText d))] := tau clk b rfl rfl rfl
  obtain ⟨u,w,h,_,ok,l,pi,res,tot⟩ := retained clk sig inv (CheckProbe.initial x) (ProbeMark.start m x) ready
  have step : At f (u+1) ⟨orientAll w.store,w.sig,w.rho⟩ [.code (mergeLoop d)] := tau clk h rfl rfl rfl
  have pair : IsPairing w.store.pi := by rw [pi]; exact hp
  have full (i) : i ∈ ends w.store.W := by
    rw [l.classified]; cases e : w.store.pcls i with
    | unclassified => exact (tot i e).elim
    | counting => exact (nofix i ((ok.known i (tot i)).1.mp e)).elim
    | nonCounting => rfl
  obtain ⟨s,path,stop,ps,st⟩ := CheckMerge.exits (orientAll w.store) (CheckOrient.orientAllPairing _ pair l.disjoint) l.disjoint
  have dir := direction path (orient w.store pair l.disjoint full)
  obtain ⟨v,exit⟩ := mergeRun clk path step
  have same : s = {w.store with pi := s.pi} := st
  let z : Env d := ⟨s,w.sig,w.rho⟩
  have led : Ledger s w.sig w.rho := by rw [same]; exact ⟨l.balanced,l.disjoint,l.classified,l.sent,l.consumed⟩
  have correct : Correct m s := by rw [same]; exact ⟨ok.fresh,ok.known,ok.arcs⟩
  have total : ∀ p, s.pcls p ≠ .unclassified := by rw [same]; exact tot
  obtain ⟨ring,no⟩ := ringAt (c := z) inv nofix led correct total stop ps dir
  have cll : At f (v+1) z [.code (cllSet d)] := tau clk exit (by change anyCounting s = false at no; simp [RunState.step,bstep,closePath,no,z]) rfl rfl
  let q : Env d := {z with store := {z.store with cll := !anyCounting z.store}}
  have set : At f (v+2) q [.code (testLocal d)] := tau clk cll rfl rfl rfl
  have yes : q.store.cll = true := by simp [q,no]
  refine ⟨v+3,q,tau clk set ?_ rfl rfl,⟨ring.matching,ring.path,ring.pair,ring.arc,ring.ends⟩,?_⟩
  · simp [RunState.step,bstep,testLocal,yes,globalCheck]
  · change s.result = x.1; rw [same]; exact res

end EulerianLE.ProbeClock

namespace EulerianLE.CircleCut
open ProbeClock ProbeMap PairEvaluation ProbeSignal LocalHistory PairFrame TrailTransfer CheckCycles GammaLift
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ u, CIO G u}
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) {ℓ : G.V}

structure Ready (ℓ : G.V) (t : ℕ) (m : Fin (G.deg ℓ) → Fin (G.deg ℓ)) (c : Env (G.deg ℓ)) : Prop where
  desc : Describes ids r (pairsOf G x) ℓ m
  circle : Circle m c
  retained : c.store.result = (x ℓ).1
  status : (ρ.cfg t).status ℓ = .running ⟨c,[.code (globalCheck _)],none⟩
  sent : ∀ i, S ρ ⟨ℓ,i⟩ t = c.sig i
  used : ∀ i, C ρ ⟨ℓ,i⟩ t = c.rho i

private theorem cutAux {d : ℕ} {P : NodeProg d (ChunkIO d)} {input : ChunkIO d} {m : Fin d → Fin d}
    {f : Hist P} (kind : P = Prog input) (ex : Execution f) (same : ∀ t a, (f t a).status = (f t 0).status)
    (sig : Signals m f) (inv : Function.Involutive m) (nf : ∀ i, m i ≠ i) (hp : IsPairing input.2) :
    ∃ t, ∃ c : Env d, ∃ st, (f t 0).status = .running st ∧ HEq st (RunState.mk c [.code (globalCheck d)] none) ∧
      Circle m c ∧ c.store.result = input.1 ∧ (f t 0).sent = c.sig ∧ (f t 0).consumed = c.rho := by
  subst P; obtain ⟨t,c,a,ok,res⟩ := positive ⟨ex,same⟩ sig inv nf hp
  exact ⟨t,c,_,a.run,HEq.rfl,ok,res,a.sent,a.used⟩

def rep (x : ∀ u, CIO G u) (ℓ : G.V) (c : Env (G.deg ℓ)) := Function.update (pairsOf G x) ℓ c.store.pi

end EulerianLE.CircleCut

namespace EulerianLE.CircleCut
open PairFrame TrailTransfer RelayCover CheckCycles
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ u, CIO G u}
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)}

def Split (t : ℕ) (p : G.Port) :=
  (S ρ p t = 2 ∧ C ρ p t = 0) ∨ (S ρ p t = 0 ∧ C ρ p t = 2)

def Painted (pp : ∀ v, Pairs (G.deg v)) (t : ℕ) (p : G.Port) := Split ρ t p ∧
  S ρ (G.link p) t = C ρ p t ∧ S ρ (partner pp p) t = C ρ p t

end EulerianLE.CircleCut

namespace EulerianLE.CircleCut
open TrailTransfer CheckCycles
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : PairFrame.Env (G.deg ℓ)}

def Clockwise (t : ℕ) (p : G.Port) := S ρ p t = 2

private theorem lex {d : ℕ} {xs : Pairs d} (ne : xs ≠ []) : ∃ a ∈ xs, lexMin xs = some a := by
  let f := fun (m : Option (Fin d × Fin d)) (a : Fin d × Fin d) => match m with
    | none => some a
    | some b => if lexLe a b then some a else some b
  have go (ys : Pairs d) (b) : ∃ a, (a = b ∨ a ∈ ys) ∧ ys.foldl f (some b) = some a := by
    induction ys generalizing b with
    | nil => exact ⟨b,Or.inl rfl,rfl⟩
    | cons u us ih =>
      simp only [List.foldl_cons, f, List.mem_cons]
      by_cases e : lexLe u b = true
      · rw [if_pos e]; obtain ⟨a,r,s⟩ := ih u; exact ⟨a,Or.inr r,s⟩
      · rw [if_neg e]; obtain ⟨a,r,s⟩ := ih b; exact ⟨a,r.imp_right Or.inr,s⟩
  cases xs with
  | nil => contradiction
  | cons b ys => simp only [List.mem_cons]; exact go ys b

end EulerianLE.CircleCut

namespace EulerianLE.MixedZone
open ProbeClock PairFrame ProbeMap PairEvaluation ProbeSignal LocalHistory TrailTransfer RelayCover CircleCut
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) {ℓ : G.V}

structure Mixed (ℓ : G.V) : Prop where
  graph : G.IsEulerian
  unique : Function.Injective ids
  pos : 1 ≤ r
  valid : ValidConfig G ids r x
  fair : IsFair ρ
  localLeader : IsLocalLeader ids r (pairsOf G x) ℓ
  counting : ∃ u, r ≤ ids u

variable (h : Mixed ρ ℓ)

def Core (ids : G.V → ℕ) (r : ℕ) (x : ∀ v, CIO G v) (ℓ : G.V) (p : G.Port) :=
  p.1 = ℓ ∨ ∃ i : Fin (G.deg ℓ), Inside (pairsOf G x) (relayTrail ids r (pairsOf G x) ⟨ℓ,i⟩).1 p

private theorem interior {pp : ∀ v, Pairs (G.deg v)} {nr : G.V → Bool} {p q : G.Port} {ys}
    (path : Route pp nr p q ys) {z} (inside : Inside pp ys z) : nr z.1 = false := by
  obtain ⟨y,hy,e⟩ := inside
  have low : nr y.1 = false := by
    clear e; induction path with
    | edge => contradiction
    | relay _ low _ ih => rcases List.mem_cons.mp hy with rfl|mem; exact low; exact ih mem
  rcases e with rfl|rfl; exact low; unfold partner; split <;> exact low

include h

theorem fixed {m} (d : Describes ids r (pairsOf G x) ℓ m) (i) : m i ≠ i := by
  intro eq; obtain ⟨q,hit,le⟩ := (d.fixed i).mp eq
  obtain ⟨z,e,f⟩ := h.localLeader.2 i; rw [hit] at e; cases e; rw [f] at le
  have := h.localLeader.1; omega

theorem cutExists : ∃ t m c, Ready ρ ℓ t m c := by
  have hl := h.localLeader.1
  obtain ⟨m,desc⟩ := existsMap (pp := pairsOf G x) h.valid.1 h.unique hl
  have kind : (roundAlg G ids r).progs x ℓ = Prog (x ℓ) := by
    change chunkProg _ (chunkKind r (ids ℓ)) _ = chunkProg _ .check _
    have hr := h.pos; unfold chunkKind; split_ifs <;> first | rfl | omega
  obtain ⟨t,c,st,hs,eq,ok,res,s,u⟩ := CircleCut.cutAux kind (execution ρ h.fair ℓ) (fun _ _ => rfl)
    (signals ρ h.graph h.unique h.pos h.valid h.fair hl desc) desc.inv (fixed ρ h desc) (h.valid.1 ℓ)
  have e : (st : RunState (G.deg ℓ) (Store (G.deg ℓ))) = ⟨c,[.code (globalCheck _)],none⟩ := eq_of_heq eq
  subst st; exact ⟨t,m,c,desc,ok,res,hs,congrFun s,congrFun u⟩

theorem host {p : G.Port} (core : Core ids r x ℓ p) (nr : NonRelay G ids r p.1) : p.1 = ℓ := by
  rcases core with eq|⟨i,inside⟩; exact eq
  obtain ⟨q,e,_⟩ := h.localLeader.2 i
  let pp := pairsOf G x
  have path : Route pp (fun v => decide (NonRelay G ids r v)) ⟨ℓ,i⟩ q (relayTrail ids r pp ⟨ℓ,i⟩).1 :=
    route (Prod.ext rfl e : relayTrail ids r pp ⟨ℓ,i⟩ = ((relayTrail ids r pp ⟨ℓ,i⟩).1,some q))
  have := interior path inside; simp [nr] at this

theorem noCount {p : G.Port} (core : Core ids r x ℓ p) : ids p.1 < r := by
  by_contra! le; have e := host ρ h core (le.trans (Nat.le_succ _))
  rw [e] at le; have := h.localLeader.1; omega

theorem cross {p} (core : Core ids r x ℓ p) : Core ids r x ℓ (G.link p) := by
  let pp := pairsOf G x
  obtain ⟨i,src⟩ : ∃ i : Fin (G.deg ℓ), p = ⟨ℓ,i⟩ ∨ Inside pp (relayTrail ids r pp ⟨ℓ,i⟩).1 p := by
    rcases core with e|⟨i,intr⟩
    · obtain ⟨v,i⟩ := p; change v = ℓ at e; subst v; exact ⟨i,Or.inl rfl⟩
    · exact ⟨i,Or.inr intr⟩
  obtain ⟨q,e,last⟩ := h.localLeader.2 i
  have path : Route pp (fun v => decide (NonRelay G ids r v)) ⟨ℓ,i⟩ q (relayTrail ids r pp ⟨ℓ,i⟩).1 :=
    route (Prod.ext rfl e : relayTrail ids r pp ⟨ℓ,i⟩ = ((relayTrail ids r pp ⟨ℓ,i⟩).1,some q))
  have step : G.link p = ⟨ℓ,i⟩ ∨ G.link p = q ∨ Inside pp (relayTrail ids r pp ⟨ℓ,i⟩).1 (G.link p) := by
    rcases src with rfl|s; exact Or.inr (across path).1; exact (across path).2 p s
  rcases step with e|e|inside
  · left; rw [e]
  · left; rw [e]; exact last
  · exact Or.inr ⟨i,inside⟩

theorem paired {p} (core : Core ids r x ℓ p) : Core ids r x ℓ (partner (pairsOf G x) p) := by
  rcases core with eq|⟨i,z,hz,eq⟩
  · left; unfold partner; split <;> exact eq
  · refine Or.inr ⟨i,z,hz,?_⟩; rcases eq with rfl|rfl
    · exact Or.inr rfl
    · exact Or.inl (TrailMate.mate (pp := pairsOf G x) h.valid.1 _).2

theorem shared : ∃ v : G.V, (∃ i, Core ids r x ℓ ⟨v,i⟩) ∧ (∃ j, ¬ Core ids r x ℓ ⟨v,j⟩) := by
  by_contra! same
  obtain ⟨v,hv⟩ := h.counting
  have full (w) (path : Relation.ReflTransGen G.Adjacent ℓ w) : ∀ i, Core ids r x ℓ ⟨w,i⟩ := by
    induction path with
    | refl => exact fun _ => Or.inl rfl
    | tail _ edge ih =>
      obtain ⟨⟨u,i⟩,rfl,rfl⟩ := edge
      exact same _ ⟨_,cross ρ h (ih i)⟩
  obtain ⟨⟨u,i⟩⟩ := h.graph.2.1
  have port : Nonempty (Fin (G.deg v)) := by
    cases h.graph.2.2 u v with
    | refl => exact ⟨i⟩
    | tail _ e => obtain ⟨p,_,rfl⟩ := e; exact ⟨(G.link p).2⟩
  obtain ⟨i⟩ := port
  exact (noCount ρ h (full v (h.graph.2.2 _ _) i)).not_ge hv

end EulerianLE.MixedZone

namespace EulerianLE.MixedZone
open ProbeClock PairFrame ProbeMap PairEvaluation ProbeSignal LocalHistory TrailTransfer RelayCover CircleCut CheckCycles GammaLift
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ u, CIO G u}
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)}

theorem away (h : Mixed ρ ℓ) (c : Env (G.deg ℓ)) : Away ids r (pairsOf G x) (rep x ℓ c) := by
  intro v ne; exact Function.update_of_ne (show v ≠ ℓ by rintro rfl; exact ne h.localLeader.1) _ _

theorem pairing (h : Mixed ρ ℓ) (a : Ready ρ ℓ t m c) (v) : IsPairing (rep x ℓ c v) := by
  by_cases e : v = ℓ
  · subst v; simpa [rep] using a.circle.matching
  · simpa [rep,e,pairsOf] using h.valid.1 v

private theorem rootConnected (h : Mixed ρ ℓ) (a : Ready ρ ℓ t m c) (i j : Fin (G.deg ℓ)) :
    SameCircuit (rep x ℓ c) ⟨ℓ,i⟩ ⟨ℓ,j⟩ := by
  have arc (i j : Fin (G.deg ℓ)) (mem : (i,j) ∈ c.store.W) := trail (away ρ h c) ((a.desc.edge i j).mpr (a.circle.arc i j mem))
  have conn := a.circle.path i j
  induction conn with
  | refl => exact .refl _
  | matchEdge e =>
    have eq := lookup (a.circle.matching.nodup_iff.mpr (List.nodup_finRange _)) e
    exact .rel _ _ (Or.inr (by simp [partner,rep,eq]))
  | arc e => rcases e with l|l; exact arc _ _ l; exact .symm _ _ (arc _ _ l)
  | symm _ ih => exact .symm _ _ ih
  | trans _ _ l r => exact .trans _ _ _ l r

private theorem paintTrail (h : Mixed ρ ℓ) (a : Ready ρ ℓ t m c) (i : Fin (G.deg ℓ)) :
    let p : G.Port := ⟨ℓ,i⟩
    let pp := pairsOf G x
    S ρ (G.link p) t = C ρ p t ∧ ∀ y ∈ (relayTrail ids r pp p).1,
      C ρ y t = S ρ p t ∧ S ρ (partner pp y) t = S ρ p t ∧ C ρ (partner pp y) t = C ρ p t ∧
      S ρ y t = C ρ p t ∧ S ρ (G.link y) t = C ρ y t ∧ S ρ (G.link (partner pp y)) t = C ρ (partner pp y) t := by
  let p : G.Port := ⟨ℓ,i⟩; let q : G.Port := ⟨ℓ,m i⟩; let pp := pairsOf G x
  have diff : i ≠ m i := by
    exact Ne.symm (fixed ρ h a.desc i)
  have hit : succPort ids r pp p = some q := (a.desc.edge _ _).mpr ⟨rfl,diff⟩
  have path : Route pp (fun v => decide (NonRelay G ids r v)) p q (relayTrail ids r pp p).1 :=
    route (Prod.ext rfl hit : relayTrail ids r pp p = ((relayTrail ids r pp p).1,some q))
  have lim (i) : S ρ ⟨ℓ,i⟩ t ≤ 2 := by rw [a.sent]; rcases (a.circle.ends i).2.2 with v|v <;> omega
  have fwd := ((PairBridge.edgeLaw G h.graph ids h.unique r h.pos x h.valid ρ h.fair p q h.localLeader.1.ge hit).1 t (lim i) (lim (m i))).1
  obtain ⟨s,r',_⟩ := a.circle.ends i
  have there : C ρ q t = S ρ p t := (a.used _).trans (r'.trans (a.sent _).symm)
  have back : C ρ p t = S ρ q t := (a.used _).trans (s.symm.trans (a.sent _).symm)
  obtain ⟨front,_,interior⟩ := FullTrail.tight ρ path t fwd there back
  exact ⟨front,by rw [← back] at interior; exact interior⟩

theorem painted (h : Mixed ρ ℓ) (a : Ready ρ ℓ t m c) (z : G.Port) (core : Core ids r x ℓ z) : Painted ρ (rep x ℓ c) t z := by
  let pp := pairsOf G x
  have src (i) : Split ρ t ⟨ℓ,i⟩ := by unfold Split; rw [a.sent,a.used]; exact (a.circle.ends i).2.2
  have changePair (v : G.Port) (ne : v.1 ≠ ℓ) : partner (rep x ℓ c) v = partner pp v := by
    unfold partner rep; rw [Function.update_of_ne ne]
  by_cases root : z.1 = ℓ
  · obtain ⟨v,i⟩ := z; change v = ℓ at root; subst v
    refine ⟨src i,(paintTrail ρ h a i).1,?_⟩
    obtain ⟨j,e⟩ := GammaCut.touches (M := c.store.pi) (a.circle.matching.mem_iff.mpr (List.mem_finRange i))
    have hit := lookup (a.circle.matching.nodup_iff.mpr (List.nodup_finRange _)) e
    have eq : partner (rep x ℓ c) ⟨ℓ,i⟩ = ⟨ℓ,j⟩ := by simp [partner,rep,hit]
    rw [eq,a.sent,a.used]
    rcases e with fj|bj
    · obtain ⟨l,_,_,s⟩ := a.circle.pair _ fj; exact s.trans l.symm
    · obtain ⟨_,s,r',_⟩ := a.circle.pair _ bj; exact s.trans r'.symm
  obtain ⟨i,y,hy,e⟩ := core.resolve_left root
  have color := src i
  obtain ⟨cy,sw,cw,sy,wy,ww⟩ := (paintTrail ρ h a i).2 y hy
  unfold Painted; rw [changePair z root]
  rcases e with rfl|rfl
  · refine ⟨?_,wy,sw.trans cy.symm⟩; unfold Split at color ⊢; rw [sy,cy]; exact color.symm.imp And.symm And.symm
  · refine ⟨?_,ww,?_⟩
    · unfold Split at color ⊢; rw [sw,cw]; exact color
    · rw [(TrailMate.mate (pp := pp) h.valid.1 y).2]; exact sy.trans cw.symm

theorem port (h : Mixed ρ ℓ) (v : G.V) : Nonempty (Fin (G.deg v)) := by
  obtain ⟨⟨u,i⟩⟩ := h.graph.2.1
  have path := h.graph.2.2 u v
  cases path with
  | refl => exact ⟨i⟩
  | tail _ e => obtain ⟨p,_,rfl⟩ := e; exact ⟨(G.link p).2⟩

theorem launch (h : Mixed ρ ℓ) (a : Ready ρ ℓ t m c) :
    ∃ j : Fin (G.deg ℓ), Clockwise ρ t ⟨ℓ,j⟩ ∧ (lexMin c.store.pi).map Prod.snd = some j := by
  have ne : c.store.pi ≠ [] := by
    intro e; obtain ⟨i⟩ := port ρ h ℓ
    have mem := a.circle.matching.mem_iff.mpr (List.mem_finRange i); simp [e] at mem
  obtain ⟨b,hb,pick⟩ := CircleCut.lex ne
  refine ⟨b.2,(a.sent b.2).trans (a.circle.pair b hb).2.2.2,?_⟩
  rw [pick]; rfl

end EulerianLE.MixedZone

namespace EulerianLE.MixedZone
open PairEvaluation LocalHistory TrailTransfer RelayCover
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) {ℓ : G.V}

/-- The reverse flow is never greater at the upstream endpoint than it
was at any previous cut, even while the flows are in flight. -/
private theorem downstream {pp : ∀ v, Pairs (G.deg v)} {nr : G.V → Bool} {p q : G.Port} {ys}
    (path : Route pp nr p q ys) (t : ℕ) (fw : ForwardsAway ρ pp ys t) :
    ∀ y ∈ ys, C ρ p t ≤ S ρ y t ∧ C ρ q t ≤ S ρ (partner pp y) t := by
  have wire (p) : C ρ p t ≤ S ρ (G.link p) t := by
    have := PulseAccounting.ledger ρ t p; unfold C S; omega
  induction path with
  | edge => simp
  | @relay p q y ys eq _ path ih =>
    have later : ForwardsAway ρ pp ys t := fun z hz => fw z (List.mem_cons_of_mem _ hz)
    have lo : C ρ p t ≤ S ρ y t := by rw [←eq]; exact wire p
    have hi := (wire q).trans (cut ρ path t later).1
    intro z hz; rcases List.mem_cons.mp hz with rfl|mem
    · exact ⟨lo,hi⟩
    · obtain ⟨l,r⟩ := ih later z mem; exact ⟨lo.trans ((fw y List.mem_cons_self).2.trans l),r⟩

variable (h : Mixed ρ ℓ)
include h

private theorem counting (u : G.V) (hu : r ≤ ids u) :
    CounterResponse.Profile (fun t a => view (ρ.cfg t) u a) ∧ CounterResponse.Extra (x u) (fun t a => view (ρ.cfg t) u a) := by
  have kind : (roundAlg G ids r).progs x u = chunkProg (G.deg u) .counting (x u) := by
    change chunkProg _ (chunkKind r (ids u)) _ = _
    simp [chunkKind,hu,show r ≠ 0 from Nat.ne_of_gt h.pos]
  exact ⟨CounterResponse.profile (x := x u) (execution ρ h.fair u) kind,
    CounterResponse.extra (execution ρ h.fair u) (fun _ _ => rfl) kind⟩

theorem other {p : G.Port} (hp : r ≤ ids p.1) : ∃ q, succPort ids r (pairsOf G x) p = some q ∧ r ≤ ids q.1 := by
  obtain ⟨⟨v,i⟩,hit,nr,_,back⟩ := TrailMate.successor (pp := pairsOf G x) h.valid.1 p (show NonRelay G ids r p.1 from hp.trans (Nat.le_succ _))
  refine ⟨_,hit,?_⟩; change r ≤ ids v
  by_contra! lt; change r ≤ ids v + 1 at nr
  have hl := h.localLeader.1
  have eq : v = ℓ := h.unique (by omega); subst v
  obtain ⟨z,e,u⟩ := h.localLeader.2 i; rw [back] at e; cases e; rw [u] at hp; omega

theorem cap (p : G.Port) (hp : r ≤ ids p.1) (t) : S ρ p t ≤ 2 ∧ (S ρ p t = 2 → 0 < C ρ p t) :=
  (counting ρ h p.1 hp).1.bounded t p.2

theorem sent (p : G.Port) (hp : r ≤ ids p.1) : ∃ t, ∀ u, t ≤ u → S ρ p u = 2 := by
  obtain ⟨q,hit,hq⟩ := other ρ h hp
  have edge := (PairBridge.edgeLaw G h.graph ids h.unique r h.pos x h.valid ρ h.fair p q (hp.trans (Nat.le_succ _)) hit).2.1
    (fun t => ⟨(cap ρ h p hp t).1,(cap ρ h q hq t).1⟩)
  obtain ⟨t,first⟩ := (counting ρ h q.1 hq).2.first
  obtain ⟨u,arr⟩ := edge.2.1 t
  have positive := (first q.2).trans_le arr
  obtain ⟨s,le,ans⟩ := (counting ρ h p.1 hp).1.answers u
  have yes : S ρ p s = 2 := ans p.2 (positive.trans_le (TrailWire.mono ρ _ le))
  exact ⟨s,fun u su => le_antisymm (cap ρ h p hp u).1 (yes.ge.trans (QuietExit.sentMono ρ su p))⟩

theorem countDone (v : G.V) (hv : r ≤ ids v) : ρ.CompletesWith v (x v) := by
  have delivery (i : Fin (G.deg v)) : ∃ t, ∀ u, t ≤ u → 2 ≤ (ρ.cfg u).delivered ⟨v,i⟩ := by
    let p : G.Port := ⟨v,i⟩
    obtain ⟨q,hit,hq⟩ := other ρ h (p := p) hv
    have edge := (PairBridge.edgeLaw G h.graph ids h.unique r h.pos x h.valid ρ h.fair p q (hv.trans (Nat.le_succ _)) hit).2.1
      (fun t => ⟨(cap ρ h p hv t).1,(cap ρ h q hq t).1⟩)
    obtain ⟨t,full⟩ := sent ρ h q hq; obtain ⟨w,hw⟩ := edge.2.1 t
    exact ⟨w,fun u le => (full t le_rfl).ge.trans (hw.trans (TrailWire.mono ρ _ le))⟩
  choose f hf using delivery
  obtain ⟨t,_,done⟩ := (counting ρ h v hv).2.returns ⟨Finset.univ.sup f,fun u le i => hf i u ((Finset.le_sup (f := f) (Finset.mem_univ i)).trans le)⟩
  exact ⟨t,done⟩

/-- A second pulse at one side of an exterior relay presupposes a
completed forward in the other direction. In particular, its first two
forwards cannot both start from the same side. -/
theorem split (z : G.Port) (out : ¬ Core ids r x ℓ z) (relay : ¬ NonRelay G ids r z.1) :
    (∀ t, D ρ z t ≤ 2 ∧ (2 ≤ D ρ z t → 0 < S ρ z t)) ∧
    ∃ t, ∀ u, t ≤ u → C ρ z u = 2 ∧ S ρ z u = 2 := by
  let pp := pairsOf G x
  obtain ⟨⟨v,i⟩,nr,y,hy,side⟩ := (cover h.valid z).resolve_left relay
  have hv : r ≤ ids v := by
    change r ≤ ids v + 1 at nr; by_contra! lt
    have hl := h.localLeader.1; have e : v = ℓ := h.unique (by omega); subst v
    exact out (Or.inr ⟨i,y,hy,side⟩)
  let p : G.Port := ⟨v,i⟩
  obtain ⟨q,hit,hq⟩ := other ρ h (p := p) hv
  have path : Route pp (fun v => decide (NonRelay G ids r v)) p q (relayTrail ids r pp p).1 :=
    route (Prod.ext rfl hit : relayTrail ids r pp p = ((relayTrail ids r pp p).1,some q))
  have caps t := And.intro (cap ρ h p hv t).1 (cap ρ h q hq t).1
  have law := PairBridge.edgeLaw G h.graph ids h.unique r h.pos x h.valid ρ h.fair p q nr hit
  obtain ⟨a,pa⟩ := sent ρ h p hv; obtain ⟨b,qb⟩ := sent ρ h q hq
  obtain ⟨⟨k,stable⟩,_⟩ := law.2.2 caps ⟨max a b,pa _ (le_max_left _ _),qb _ (le_max_right _ _)⟩ y hy
  constructor
  · intro t
    have fw := (law.1 t (caps t).1 (caps t).2).1
    obtain ⟨up,dn⟩ := (cut ρ path t fw).2.2 y hy
    obtain ⟨lo,hi⟩ := downstream ρ path t fw y hy
    have wire : D ρ z t ≤ S ρ (G.link z) t := by have := TrailWire.wire ρ z t; unfold D S; omega
    rcases side with rfl|rfl
    · have bnd := wire.trans up; have top := cap ρ h p hv t
      exact ⟨bnd.trans top.1,fun two => (top.2 (le_antisymm top.1 (two.trans bnd))).trans_le lo⟩
    · have bnd := wire.trans dn; have top := cap ρ h q hq t
      exact ⟨bnd.trans top.1,fun two => (top.2 (le_antisymm top.1 (two.trans bnd))).trans_le hi⟩
  · refine ⟨k,fun u le => ?_⟩; obtain ⟨a,b,c,d⟩ := stable u le
    rcases side with rfl|rfl; exact ⟨a,d⟩; exact ⟨c,b⟩

end EulerianLE.MixedZone

namespace EulerianLE.MixedZone
open ProbeClock PairFrame TrailTransfer RelayCover CircleCut CheckCycles
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)}

variable (h : Mixed ρ ℓ) (a : Ready ρ ℓ t m c)
include h

theorem link_iff (p) : Core ids r x ℓ (G.link p) ↔ Core ids r x ℓ p := by
  exact ⟨fun co => G.link_involutive p ▸ cross ρ h co,cross ρ h⟩

theorem original_iff (p) : Core ids r x ℓ (partner (pairsOf G x) p) ↔ Core ids r x ℓ p := by
  exact ⟨fun co => (TrailMate.mate (pp := pairsOf G x) h.valid.1 p).2 ▸ paired ρ h co,paired ρ h⟩

theorem old {p q} (same : SameCircuit (pairsOf G x) p q) : Core ids r x ℓ p ↔ Core ids r x ℓ q := by
  induction same with
  | refl => rfl
  | rel p q e => rcases e with rfl|rfl; exact (link_iff ρ h p).symm; exact (original_iff ρ h p).symm
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ l r => exact l.trans r

include a

theorem partner_iff (p : G.Port) : Core ids r x ℓ (partner (rep x ℓ c) p) ↔ Core ids r x ℓ p := by
  by_cases eq : p.1 = ℓ
  · refine iff_of_true (Or.inl ?_) (Or.inl eq); unfold partner; split <;> exact eq
  · unfold partner rep; rw [Function.update_of_ne eq]; exact original_iff ρ h p

theorem lift {p q} (same : SameCircuit (pairsOf G x) p q) : SameCircuit (rep x ℓ c) p q := by
  induction same with
  | refl => exact .refl _
  | rel z w hzw =>
    rcases hzw with e|e
    · exact .rel _ _ (Or.inl e)
    · subst w; obtain ⟨v,i⟩ := z; by_cases hv : v = ℓ
      · subst v; unfold partner; split <;> exact rootConnected ρ h a _ _
      · exact .rel _ _ (Or.inr (by simp [partner,rep,hv]))
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ l r => exact .trans _ _ _ l r

theorem connect {p q} (left : Core ids r x ℓ p) (right : Core ids r x ℓ q) : SameCircuit (rep x ℓ c) p q := by
  have toRoot (z : G.Port) (co : Core ids r x ℓ z) : ∃ i, SameCircuit (rep x ℓ c) z ⟨ℓ,i⟩ := by
    obtain ⟨⟨v,i⟩,s,nr⟩ := h.valid.2.1 z
    have e : v = ℓ := host ρ h ((old ρ h s).mp co) nr; subst v
    exact ⟨i,lift ρ h a s⟩
  obtain ⟨i,l⟩ := toRoot p left; obtain ⟨j,r⟩ := toRoot q right
  exact .trans _ _ _ l (.trans _ _ _ (rootConnected ρ h a i j) (.symm _ _ r))

theorem escape {p} (outside : ¬ Core ids r x ℓ p) : ∃ q, SameCircuit (rep x ℓ c) p q ∧ r ≤ ids q.1 := by
  obtain ⟨q,s,nr⟩ := h.valid.2.1 p
  refine ⟨q,lift ρ h a s,?_⟩
  by_contra! lt; change r ≤ ids q.1 + 1 at nr; have hl := h.localLeader.1
  exact outside ((old ρ h s).mpr (Or.inl (h.unique (by omega))))

theorem colors (p : G.Port) (co : Core ids r x ℓ p) :
    (Clockwise ρ t (G.link p) ↔ ¬ Clockwise ρ t p) ∧ (Clockwise ρ t (partner (rep x ℓ c) p) ↔ ¬ Clockwise ρ t p) := by
  obtain ⟨s,w,l⟩ := painted ρ h a p co
  unfold Split at s; unfold Clockwise; rw [w,l]; omega

end EulerianLE.MixedZone

namespace EulerianLE.MixedZone
open Function PairFrame CircleCut
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)}
    (h : Mixed ρ ℓ) (a : Ready ρ ℓ t m c)

def PortCW (ℓ : G.V) (t : ℕ) (p : G.Port) := Core ids r x ℓ p ∧ Clockwise ρ t p

def Border (ids : G.V → ℕ) (r : ℕ) (x : ∀ v, CIO G v) (ℓ v : G.V) :=
  ∃ i, ¬ Core ids r x ℓ ⟨v,i⟩

include h a

theorem nextCW {p} (cp : PortCW ρ ℓ t p) : PortCW ρ ℓ t (nextOut (rep x ℓ c) p) := by
  have across := cross ρ h cp.1
  exact ⟨(partner_iff ρ h a _).mpr across, (colors ρ h a _ across).2.mpr
    (fun q => (colors ρ h a _ cp.1).1.mp q cp.2)⟩

theorem orbit {p q} (start : PortCW ρ ℓ t p) (stop : PortCW ρ ℓ t q) :
    let f := nextOut (rep x ℓ c)
    ∃ n < minimalPeriod f p, f^[n] p = q := by
  classical
  let pp := rep x ℓ c; let f := nextOut pp
  have pair := pairing ρ h a
  have inj : Injective f := (show Involutive (partner pp) from fun i => (TrailMate.mate pair i).2).injective.comp G.link_involutive.injective
  let seen (y : G.Port) := ∃ n : ℕ, f^[n] p = y
  have cycle (y) : seen y ↔ seen (f y) := by
    constructor
    · rintro ⟨n,rfl⟩; exact ⟨n+1,iterate_succ_apply' f n _⟩
    · rintro ⟨n,e⟩
      have pos := minimalPeriod_pos_of_mem_periodicPts (inj.mem_periodicPts p)
      have add : f^[n + minimalPeriod f p] p = f y := by
        rw [iterate_add_apply,show f^[minimalPeriod f p] p = p from isPeriodicPt_minimalPeriod f p,e]
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show n + minimalPeriod f p ≠ 0 by omega)
      rw [hk,iterate_succ_apply'] at add; exact ⟨k,inj add⟩
  let chosen (z) := if Clockwise ρ t z then z else partner pp z
  let property (z) := Core ids r x ℓ z ∧ seen (chosen z)
  have pairStep (z) (co : Core ids r x ℓ z) : chosen (partner pp z) = chosen z := by
    have swap : Clockwise ρ t (partner pp z) ↔ ¬ Clockwise ρ t z := (colors ρ h a _ co).2
    by_cases e : Clockwise ρ t z <;> simp [chosen,swap,e]
    exact (TrailMate.mate pair z).2
  have across (z) (co : Core ids r x ℓ z) (yes : Clockwise ρ t z) : seen (chosen z) ↔ seen (chosen (G.link z)) := by
    simpa [chosen,yes,(colors ρ h a z co).1,f,nextOut] using cycle z
  have move (z) (co : Core ids r x ℓ z) : seen (chosen z) ↔ seen (chosen (G.link z)) := by
    by_cases e : Clockwise ρ t z
    · exact across _ co e
    · simpa only [G.link_involutive z] using (across _ (cross ρ h co) ((colors ρ h a _ co).1.mpr e)).symm
  have same {u v} (path : SameCircuit pp u v) : property u ↔ property v := by
    induction path with
    | refl => rfl
    | rel z w step =>
      rcases step with rfl|rfl
      · unfold property; rw [link_iff ρ h z]; exact and_congr_right (move z)
      · have eq : Core ids r x ℓ (partner pp z) ↔ Core ids r x ℓ z := partner_iff ρ h a z
        unfold property; rw [eq]; apply and_congr_right; intro hz; rw [pairStep _ hz]
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ l r => exact l.trans r
  have initial : property p := ⟨start.1,0,by simp [chosen,start.2]⟩
  obtain ⟨n,e⟩ := ((same (connect ρ h a start.1 stop.1)).mp initial).2
  have eq : chosen q = q := if_pos stop.2
  exact ⟨n % minimalPeriod f p,Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts (inj.mem_periodicPts p)),
    iterate_mod_minimalPeriod_eq.trans (e.trans eq)⟩

theorem boundaryPort : ∃ p, PortCW ρ ℓ t p ∧ Border ids r x ℓ p.1 := by
  obtain ⟨v,⟨i,core⟩,outside⟩ := shared ρ h
  let p : G.Port := ⟨v,i⟩
  by_cases e : Clockwise ρ t p
  · exact ⟨p,⟨core,e⟩,outside⟩
  · have co := (partner_iff ρ h a p).mpr core
    refine ⟨_,⟨co,(colors ρ h a p core).2.mpr e⟩,?_⟩
    unfold partner; split <;> exact outside

end EulerianLE.MixedZone

namespace EulerianLE.MixedZone
open Function PairFrame CircleCut
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)}
    {j : Fin (G.deg ℓ)}

/-- Number virtual pairs, not hosts. `k` is the first pair on a host
also containing an exterior pair. The entry numbered n repeats the root. -/
structure Walk (ℓ : G.V) (t : ℕ) (c : Env (G.deg ℓ)) (j : Fin (G.deg ℓ)) where
  n : ℕ
  k : ℕ
  p : ℕ → G.Port
  pos : 0 < k
  bound : k < n
  root : p 0 = ⟨ℓ,j⟩
  wrap : p n = p 0
  succ : ∀ i, p (i+1) = nextOut (rep x ℓ c) (p i)
  cw : ∀ i, PortCW ρ ℓ t (p i)
  span : ∀ q, PortCW ρ ℓ t q → ∃ i < n, p i = q
  unique : ∀ i l, i < n → l < n → p i = p l → i = l
  witness : Border ids r x ℓ (p k).1
  before : ∀ i < k, ¬ Border ids r x ℓ (p i).1

variable (h : Mixed ρ ℓ) (a : Ready ρ ℓ t m c)
include h a

theorem walk (first : Clockwise ρ t ⟨ℓ,j⟩) : Nonempty (Walk ρ ℓ t c j) := by
  classical
  let p : G.Port := ⟨ℓ,j⟩; let f := nextOut (rep x ℓ c)
  have root : PortCW ρ ℓ t p := ⟨Or.inl rfl,first⟩
  have all (i : ℕ) : PortCW ρ ℓ t (f^[i] p) := by
    induction i with
    | zero => exact root
    | succ i ih => rw [iterate_succ_apply']; exact nextCW ρ h a ih
  have ex : ∃ i : ℕ, Border ids r x ℓ (f^[i] p).1 := by
    obtain ⟨z,cw,b⟩ := boundaryPort ρ h a
    obtain ⟨i,_,e⟩ := orbit ρ h a root cw; exact ⟨i,by change f^[i] p = z at e; rw [e]; exact b⟩
  let k := Nat.find ex
  have border : Border ids r x ℓ (f^[k] p).1 := Nat.find_spec ex
  have pos : 0 < k := by
    by_contra! no; rw [Nat.eq_zero_of_le_zero no] at border
    obtain ⟨i,none⟩ := border; exact none (Or.inl rfl)
  have bound : k < minimalPeriod f p := by
    obtain ⟨i,lt,eq⟩ := orbit ρ h a root (all k)
    exact lt_of_le_of_lt (Nat.find_min' ex (m := i) (by change f^[i] p = f^[k] p at eq; rw [eq]; exact border)) lt
  exact ⟨⟨minimalPeriod f p,k,fun i => f^[i] p,pos,bound,rfl,isPeriodicPt_minimalPeriod f p,
    fun i => iterate_succ_apply' f i _,all,fun _ cw => orbit ρ h a root cw,
    fun _ _ hi hl => (iterate_eq_iterate_iff_of_lt_minimalPeriod hi hl).mp,border,fun _ lt => Nat.find_min ex lt⟩⟩

theorem incoming (w : Walk ρ ℓ t c j) (i) : partner (rep x ℓ c) (w.p (i+1)) = G.link (w.p i) := by
  rw [w.succ]; exact (TrailMate.mate (pairing ρ h a) _).2

end EulerianLE.MixedZone

namespace EulerianLE.FourWaves

/-- Index the edges clockwise from the initiator. A i means the clockwise
send on edge i, B i its reverse. The reflector is vertex k. -/
structure Order (n k : ℕ) (A B : ℕ → Prop) : Prop where
  pos : 0 < k
  bound : k < n
  advance : ∀ i, i+1 < n → i+1 ≠ k → A (i+1) → A i
  retreat : ∀ i, i+1 < n → i+1 ≠ k → B i → B (i+1)
  front : B (k-1) → A (k-1)
  turn : B (n-1) → B 0
  back : A k → B k

variable {n k : ℕ} {A B : ℕ → Prop}

private theorem down (h : Order n k A B) {i l : ℕ} (le : i ≤ l) (lt : l < n)
    (band : l < k ∨ k ≤ i) (hit : A l) : A i := by
  induction l,le using Nat.le_induction with
  | base => exact hit
  | succ l il ih => exact ih (by omega) (by omega) (h.advance l lt (by omega) hit)

private theorem up (h : Order n k A B) {i l : ℕ} (le : i ≤ l) (lt : l < n)
    (band : l < k ∨ k ≤ i) (hit : B i) : B l := by
  induction l,le using Nat.le_induction with
  | base => exact hit
  | succ l il ih => exact h.retreat l lt (by omega) (ih (by omega) (by omega))

/-- Exclude a reverse first arrival, without choosing a global scheduler
or naming the time at which the first arm is traversed. -/
theorem first (h : Order n k A B) :
    (∀ i < k, B i → A i) ∧ (∀ i, k ≤ i → i < n → A i → B i) ∧
    (B k → B (k-1)) ∧ (A (n-1) → B (n-1)) := by
  have pos := h.pos; have bound := h.bound
  have back (i) (le : k ≤ i) (lt : i < n) (a : A i) : B i :=
    up h le lt (Or.inr le_rfl) (h.back (down h le lt (Or.inr le_rfl) a))
  refine ⟨?_,back,?_,back _ (by omega) (by omega)⟩
  · intro i lt b; apply down h (l := k-1) (by omega) (by omega) (by omega)
    exact h.front (up h (by omega) (by omega) (by omega) b)
  · intro b; apply up h (i := 0) (by omega) (by omega) (by omega)
    exact h.turn (up h (by omega) (by omega) (by omega) b)

/-- For eventual sends the same implications hold in the other direction:
first along the short arm and back, then along the complementary arm and back. -/
theorem complete (pos : 0 < k) (bound : k < n) (start : A 0)
    (advance : ∀ i, i+1 < n → i+1 ≠ k → A i → A (i+1))
    (retreat : ∀ i, i+1 < n → i+1 ≠ k → B (i+1) → B i)
    (front : A (k-1) → B (k-1)) (turn : B 0 → B (n-1)) (back : B k → A k) :
    ∀ i < n, A i ∧ B i := by
  have left (i) (lt : i < k) : A i := by
    induction i with
    | zero => exact start
    | succ i ih => exact advance i (by omega) (by omega) (ih (by omega))
  have rev {l} (lt : l < n) (hit : B l) (i) (le : i ≤ l) (band : l < k ∨ k ≤ i) : B i := by
    induction l,le using Nat.le_induction with
    | base => exact hit
    | succ l il ih => exact ih (by omega) (retreat l lt (by omega) hit) (by omega)
  have firstBack (i) (lt : i < k) : B i := rev (l := k-1) (by omega) (front (left _ (by omega))) i (by omega) (by omega)
  have second (i) (le : k ≤ i) (lt : i < n) : B i := rev (l := n-1) (by omega) (turn (firstBack _ pos)) i (by omega) (by omega)
  intro i lt; rcases lt_or_ge i k with e|e
  · exact ⟨left i e,firstBack i e⟩
  · refine ⟨?_,second i e lt⟩
    induction i,e using Nat.le_induction with
    | base => exact back (second k le_rfl bound)
    | succ i ki ih => exact advance i lt (by omega) (ih (by omega))

end EulerianLE.FourWaves

namespace EulerianLE.WaveRules
open PairFrame PairScript
variable {d : ℕ}

inductive Role where
  | outside | root | forward | reflector | backward
  deriving DecidableEq

def Role.bit : Role → Bool
  | .reflector => true
  | _ => false

def Role.cls : Role → PortClass
  | .outside => .counting
  | _ => .nonCounting

def Goal (R : Role) (k l u v : ℕ) :=
  if R = .outside then k = 2 ∧ l = 2 ∧ u = 2 ∧ v = 2 else k = 3 ∧ l = 1 ∧ u = 1 ∧ v = 3

/-- k,l count consumptions at i,j and u,v sends at i,j, including the
probe. Only the initiator may send the third pulse without first receiving.
The reflector interchanges the two response dependencies. -/
def Paid (R : Role) (k l u v : ℕ) := R ≠ .outside →
  u ≤ 1 ∧ v ≤ 3 ∧ (0 < u → if R = .reflector then 2 < k else 0 < l) ∧
  (2 < v → R ≠ .root → if R = .reflector then 0 < l else 2 < k)

def MayI (R : Role) (k u : ℕ) :=
  if R = .outside then k < 2 ∧ (1 ≤ k → 0 < u)
  else k < 3 ∧ (2 ≤ k → R = .root ∨ R = .backward → 0 < u)

def MayJ (R : Role) (l u v : ℕ) :=
  if R = .outside then l < 2 ∧ (1 ≤ l → 0 < v)
  else l < 1 ∧ 2 ≤ v ∧ (R = .forward → 2 < v) ∧ (R = .reflector → 0 < u)

/-- Disabled rows that are still in the parallel region. If an exterior
pair has full counts it must have exited rather than being stuck here. -/
def Wait (R : Role) (k l u v : ℕ) := ¬ Goal R k l u v ∧ (R ≠ .outside →
  (R = .root → 2 < v) ∧ (0 < l → R ≠ .reflector → 0 < u) ∧
  (2 < k → R ≠ .reflector → 2 < v) ∧ (R = .reflector → (2 < k → 0 < u) ∧ (0 < l → 2 < v)))

structure Mark where
  cls : Bool := false
  post : Bool := false
  peek : Bool := false

def Mark.Stored (b : Mark) (R : Role) (i j : Fin d) (s : Store d) :=
  (R = .outside → s.qcls i ≠ .nonCounting ∧ s.qcls j ≠ .nonCounting) ∧
  (b.cls = true → s.qcls i = R.cls ∧ s.qcls j = R.cls) ∧
  (b.post = true → s.qout i = some (.one R.bit) ∧ s.qout j = some (.one R.bit))

def Unchanged (R : Role) (i j : Fin d) (z w : Store d) :=
  w.pi = z.pi ∧ w.result = z.result ∧ (∀ p, w.qcls p = z.qcls p ∨ w.qcls p = R.cls) ∧ ∀ p, p ≠ i → p ≠ j → w.qout p = z.qout p ∧ w.qcls p = z.qcls p

theorem same {R : Role} (i j : Fin d) (z : Store d) : Unchanged R i j z z := ⟨rfl,rfl,fun _ => Or.inl rfl,fun _ _ _ => ⟨rfl,rfl⟩⟩

def busy (z : Store d) := z.pi.any fun b => decide (z.qcls b.1 ≠ .nonCounting)

def Need (R : Role) (z : Store d) := (R = .forward → busy z = false) ∧ (R = .reflector → busy z = true)

abbrev Next (d : ℕ) := ℕ → ℕ → ℕ → ℕ → Mark → St d → Prop

def Rule (i j : Fin d) (R : Role) (relay : Bool) (nxt : Next d) (k l u v : ℕ) (b : Mark) (z : Env d) : BStep d (Store d) → Prop
  | .finished => Goal R k l u v ∧ b.post = true ∧ (relay = true → b.cls = true)
  | .halt => False
  | .tau w s => w.sig = z.sig ∧ Unchanged R i j z.store w.store ∧ ∃ a : Mark,
      a.Stored R i j w.store ∧ (a.peek = true → b.peek = true) ∧ nxt k l u v a s
  | .send p w s => w.store = z.store ∧ w.sig = Function.update z.sig p (z.sig p + 1) ∧
      ((p = i ∧ Paid R k l (u+1) v ∧ nxt k l (u+1) v b s) ∨
       (p = j ∧ Paid R k l u (v+1) ∧ nxt k l u (v+1) b s))
  | .block g f => g.need = 1 ∧ (∀ p ∈ g.ports, p = i ∨ p = j) ∧ Wait R k l u v ∧
      (relay = true → R ≠ .outside → 2 ≤ k → b.cls = true) ∧
      (MayI R k u ∧ (R ≠ .outside ∨ i ∈ g.ports) → i ∈ g.ports ∧ (f i).1.store = z.store ∧ (f i).1.sig = z.sig ∧
        nxt (if g.take then k+1 else k) l u v {b with peek := !g.take} (f i).2) ∧
      (MayJ R l u v ∧ (R ≠ .outside ∨ j ∈ g.ports) → j ∈ g.ports ∧ (f j).1.store = z.store ∧ (f j).1.sig = z.sig ∧
        nxt k (if g.take then l+1 else l) u v {b with peek := !g.take} (f j).2)

def Script (i j : Fin d) (R : Role) (relay : Bool) : ℕ → Next d
  | 0 => fun k l u v b s => s = [] ∧ Goal R k l u v ∧ b.post = true ∧ (relay = true → b.cls = true)
  | n+1 => fun k l u v b s => ∀ z : Env d, z.sig i = u → z.sig j = v → b.Stored R i j z.store →
      (relay = true → b.peek = true → 2 ≤ k → Need R z.store) → Rule i j R relay (Script i j R relay n) k l u v b z (bstep z s)

end EulerianLE.WaveRules

namespace EulerianLE.WaveRules
open PairFrame PairScript
variable {d : ℕ} {i j : Fin d} {a : Fin d × Fin d} {R : Role} {relay : Bool} {n k l u v : ℕ}

def bare (r : Bool) : Mark := {cls := r}
def held (r : Bool) : Mark := {cls := r,peek := true}
def posted (r : Bool) : Mark := {cls := r,post := true}

private theorem sides (i j : Fin d) : ∀ p ∈ ({i,j} : Finset (Fin d)), p = i ∨ p = j := by simp

private theorem returned (ends : a = (i,j) ∨ a = (j,i)) (done : Goal R k l u v) :
    Script i j R relay (n+3) k l u v (bare relay) (AtOR a i j (.ret (.one R.bit))) := by
  intro z _ _ h _; refine ⟨rfl,same _ _ _,bare relay,h,id,?_⟩
  intro w _ _ ok _
  have fr : Unchanged R i j w.store (setOut a (.one R.bit) w.store) := by
    refine ⟨rfl,rfl,fun _ => Or.inl rfl,?_⟩; intro p pi pj
    rcases ends with rfl|rfl <;> simp [setOut,pi,pj]
  refine ⟨rfl,fr,posted relay,⟨ok.1,ok.2.1,?_⟩,id,?_⟩
  · intro _; change (setOut a (.one R.bit) w.store).qout i = some (.one R.bit) ∧ (setOut a (.one R.bit) w.store).qout j = some (.one R.bit)
    rcases ends with rfl|rfl <;> simp [setOut,Function.update]
  · intro y _ _ hw _; refine ⟨rfl,same _ _ _,posted relay,hw,id,?_⟩
    cases n with
    | zero => exact ⟨rfl,done,rfl,id⟩
    | succ n => intro _ _ _ _ _; exact ⟨done,rfl,id⟩

private theorem initiate (i j : Fin d) (ne : j ≠ i) :
    Script i j .root false 10 2 0 0 2 (bare false) [.code (.orCall .initiator i j (Finish (i,j)))] := by
  intro z _ _ h _; refine ⟨rfl,same _ _ _,bare false,h,id,?_⟩
  intro z _ _ _ _; refine ⟨rfl,rfl,Or.inr ⟨rfl,by simp [Paid],?_⟩⟩
  intro z _ _ _ _; refine ⟨rfl,sides _ _,by simp [Wait,Goal],by simp,by simp [MayI],fun _ => ⟨by simp,rfl,rfl,?_⟩⟩
  change Script i j .root false 7 2 0 0 3 (held false) (AtOR (i,j) i j (if j = i then .i6 else .i11))
  rw [if_neg ne]
  intro z _ _ _ _; refine ⟨rfl,by simp,by simp [Wait,Goal],by simp,by simp [MayI],fun _ => ⟨by simp,rfl,rfl,?_⟩⟩
  intro z _ _ _ _; refine ⟨rfl,rfl,Or.inl ⟨rfl,by simp [Paid],?_⟩⟩
  intro z _ _ _ _; refine ⟨rfl,by simp,by simp [Wait,Goal],by simp,fun _ => ⟨by simp,rfl,rfl,?_⟩,by simp [MayJ]⟩
  exact returned (n := 1) (R := .root) (Or.inl rfl) (by simp [Goal])

private theorem reflect (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i)) :
    Script i j .reflector true 9 2 0 0 2 (bare true) [.code (Call a i j true)] := by
  intro z _ _ h _; refine ⟨rfl,same _ _ _,bare true,h,id,?_⟩
  intro z _ _ _ _; refine ⟨rfl,sides _ _,by simp [Wait,Goal],by simp [bare],fun _ => ⟨by simp,rfl,rfl,?_⟩,by simp [MayJ]⟩
  change Script i j .reflector true 7 2 0 0 2 (held true) (AtOR a i j (if i = j ∨ true = false then .f1 i else .p11))
  rw [if_neg (by simp [ne])]
  intro z _ _ _ _; refine ⟨rfl,by simp,by simp [Wait,Goal],by simp [held],fun _ => ⟨by simp,rfl,rfl,?_⟩,by simp [MayJ]⟩
  intro z _ _ _ _; refine ⟨rfl,rfl,Or.inl ⟨rfl,by simp [Paid],?_⟩⟩
  intro z _ _ _ _; refine ⟨rfl,by simp,by simp [Wait,Goal],by simp [held],by simp [MayI],fun _ => ⟨by simp,rfl,rfl,?_⟩⟩
  intro z _ _ _ _; refine ⟨rfl,rfl,Or.inr ⟨rfl,by simp [Paid],?_⟩⟩
  exact returned (n := 0) (R := .reflector) ends (by simp [Goal])

end EulerianLE.WaveRules

namespace EulerianLE.WaveRules
open PairFrame PairScript
variable {d : ℕ} {i j : Fin d} {a : Fin d × Fin d} {R : Role} {relay : Bool} {k l u v : ℕ}

private theorem firstI (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i))
    (shape : (R = .forward ∧ k = 2 ∧ l = 0 ∧ u = 0 ∧ v = 2) ∨ (R = .outside ∧ k = 1 ∧ l = 1 ∧ u = 1 ∧ v = 1)) :
    Script i j R relay 7 k l u v (held relay) (AtOR a i j (.f1 i)) := by
  intro z _ _ _ _; refine ⟨rfl,by simp,?_,fun h _ _ => h,fun _ => ⟨by simp,rfl,rfl,?_⟩,?_⟩
  · rcases shape with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp [Wait,Goal]
  · change Script i j R relay 6 (k+1) l u v (bare relay) (AtOR a i j (.f1s i (if i = i then 1 else 0)))
    rw [if_pos rfl]; intro c _ _ _ _
    simp only [AtOR,bstep,orStep,BStep.sendAt,if_true,Rule]
    refine ⟨trivial,trivial,Or.inr ⟨trivial,?_,?_⟩⟩
    · rcases shape with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp [Paid]
    · intro y _ _ _ _; refine ⟨rfl,sides _ _,?_,fun h _ _ => h,?_,fun _ => ⟨by simp,rfl,rfl,?_⟩⟩
      · rcases shape with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp [Wait,Goal]
      · rcases shape with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp [MayI]
      · change Script i j R relay 4 (k+1) (l+1) u (v+1) (bare relay) (AtOR a i j (.f2s j (1 + if j = i then 1 else 0)))
        rw [if_neg ne.symm]; intro w _ _ _ _
        simp only [AtOR,bstep,orStep,BStep.sendAt,ne.symm,if_false,Rule]
        refine ⟨trivial,trivial,Or.inl ⟨trivial,?_,?_⟩⟩
        · rcases shape with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp [Paid]
        · rcases shape with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
          · exact returned (R := .forward) (n := 0) ends (by simp [Goal])
          · exact returned (R := .outside) (n := 0) ends (by simp [Goal])
  · rcases shape with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp [MayJ,ne.symm]

private theorem firstJ (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i))
    (shape : (R = .backward ∧ k = 2 ∧ l = 0 ∧ u = 0 ∧ v = 2) ∨ (R = .outside ∧ k = 1 ∧ l = 1 ∧ u = 1 ∧ v = 1)) :
    Script i j R relay 7 k l u v (held relay) (AtOR a i j (.f1 j)) := by
  intro z _ _ _ _; refine ⟨rfl,by simp,?_,fun h _ _ => h,?_,fun _ => ⟨by simp,rfl,rfl,?_⟩⟩
  · rcases shape with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp [Wait,Goal]
  · rcases shape with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp [MayI,ne]
  · change Script i j R relay 6 k (l+1) u v (bare relay) (AtOR a i j (.f1s j (if j = i then 1 else 0)))
    rw [if_neg ne.symm]; intro c _ _ _ _
    simp only [AtOR,bstep,orStep,BStep.sendAt,ne.symm,if_false,Rule]
    refine ⟨trivial,trivial,Or.inl ⟨trivial,?_,?_⟩⟩
    · rcases shape with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp [Paid]
    · intro y _ _ _ _; refine ⟨rfl,sides _ _,?_,fun h _ _ => h,fun _ => ⟨by simp,rfl,rfl,?_⟩,?_⟩
      · rcases shape with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp [Wait,Goal]
      · change Script i j R relay 4 (k+1) (l+1) (u+1) v (bare relay) (AtOR a i j (.f2s i (0 + if i = i then 1 else 0)))
        rw [if_pos rfl]; intro w _ _ _ _
        simp only [AtOR,bstep,orStep,BStep.sendAt,if_true,Rule]
        refine ⟨trivial,trivial,Or.inr ⟨trivial,?_,?_⟩⟩
        · rcases shape with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp [Paid]
        · rcases shape with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
          · exact returned (R := .backward) (n := 0) ends (by simp [Goal])
          · exact returned (R := .outside) (n := 0) ends (by simp [Goal])
      · rcases shape with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp [MayJ]

private theorem participant (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i))
    (shape : ((R = .forward ∨ R = .backward) ∧ k = 2 ∧ l = 0 ∧ u = 0 ∧ v = 2) ∨
      (R = .outside ∧ k = 1 ∧ l = 1 ∧ u = 1 ∧ v = 1)) :
    Script i j R relay 9 k l u v (bare relay) [.code (Call a i j false)] := by
  intro z _ _ h _; refine ⟨rfl,same _ _ _,bare relay,h,id,?_⟩
  intro w _ _ _ _; refine ⟨rfl,sides _ _,?_,fun h _ _ => h,fun ok => ⟨by simp,rfl,rfl,?_⟩,fun ok => ⟨by simp,rfl,rfl,?_⟩⟩
  · rcases shape with ⟨rfl|rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp [Wait,Goal]
  · change Script i j R relay 7 k l u v (held relay) (AtOR a i j (if i = j ∨ false = false then .f1 i else .p11))
    rw [if_pos (Or.inr rfl)]; apply firstI ne ends
    rcases shape with ⟨rfl|rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp [MayI] at ok ⊢
  · change Script i j R relay 7 k l u v (held relay) (AtOR a i j (if j = j ∨ false = false then .f1 j else .p11))
    rw [if_pos (Or.inl rfl)]; apply firstJ ne ends
    rcases shape with ⟨rfl|rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> simp [MayJ] at ok ⊢

end EulerianLE.WaveRules

namespace EulerianLE.WaveRules
open PairFrame PairScript
variable {d : ℕ} {i j : Fin d} {a : Fin d × Fin d} {R : Role}

private def read (a : Fin d × Fin d) (i j p : Fin d) : Code d (Store d) := .get fun c =>
  Call a i j (decide (p = i) && busy c.store)

private theorem assign (ends : a = (i,j) ∨ a = (j,i)) (R : Role) (s : Store d) :
    Unchanged R i j s (setQcls a R.cls s) ∧ (bare true).Stored R i j (setQcls a R.cls s) := by
  constructor
  · refine ⟨rfl,rfl,?_,?_⟩
    · intro p; simp only [setQcls,Function.update_apply]; split_ifs <;> simp
    · intro p pi pj; rcases ends with rfl|rfl <;> simp [setQcls,pi,pj]
  · rcases ends with rfl|rfl <;> cases R <;> simp [Mark.Stored,Role.cls,bare,setQcls,Function.update]

private theorem readI (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i)) (role : R = .forward ∨ R = .reflector) :
    Script i j R true 10 2 0 0 2 (held true) [.code (read a i j i)] := by
  intro z _ _ h b; refine ⟨rfl,same _ _ _,bare true,⟨h.1,h.2.1,by simp [bare]⟩,by simp [bare],?_⟩
  have ok := b rfl rfl le_rfl
  change Script i j R true 9 2 0 0 2 (bare true) [.code (Call a i j (decide (i = i) && busy z.store))]
  rcases role with rfl|rfl
  · rw [ok.1 rfl,Bool.and_false]; exact participant ne ends (by simp)
  · simp only [ok.2 rfl,decide_true,eq_self,Bool.true_and]; exact reflect ne ends

private theorem readJ (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i)) :
    Script i j .backward true 10 2 0 0 2 (held true) [.code (read a i j j)] := by
  intro z _ _ h _; refine ⟨rfl,same _ _ _,bare true,⟨h.1,h.2.1,by simp [bare]⟩,by simp [bare],?_⟩
  change Script i j .backward true 9 2 0 0 2 (bare true) [.code (Call a i j (decide (j = i) && busy z.store))]
  rw [decide_eq_false ne.symm,Bool.false_and]; exact participant ne ends (by simp)

private theorem double (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i)) (role : R = .forward ∨ R = .reflector ∨ R = .backward) :
    Script i j R true 12 2 0 0 2 (bare false) [.code (.set (setQcls a .nonCounting) (.waitAt 1 {i,j} (read a i j)))] := by
  intro z _ _ _ _
  have update := assign ends R z.store
  rw [show R.cls = .nonCounting by rcases role with rfl|rfl|rfl <;> rfl] at update
  refine ⟨rfl,update.1,bare true,update.2,id,?_⟩
  intro w _ _ _ _; refine ⟨rfl,sides _ _,?_,by simp [bare],fun ok => ⟨by simp,rfl,rfl,?_⟩,fun ok => ⟨by simp,rfl,rfl,?_⟩⟩
  · rcases role with rfl|rfl|rfl <;> simp [Wait,Goal]
  · apply readI ne ends; rcases role with rfl|rfl|rfl <;> simp [MayI] at ok ⊢
  · rcases role with rfl|rfl|rfl <;> first | exact readJ ne ends | simp [MayJ] at ok

private def classify (i j : Fin d) : Code d (Store d) := .get fun c =>
  if c.sig i = 1 ∧ c.sig j = 1 then .set (setQcls (i,j) .counting) (Call (i,j) j i false)
  else
    let cw := if c.sig i = 2 then i else j
    .set (setQcls (i,j) .nonCounting) <| .waitAt 1 {i,j} (read (i,j) (if cw=i then j else i) cw)

private theorem inside (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i)) (role : R = .forward ∨ R = .reflector ∨ R = .backward) :
    Script i j R true 13 2 0 0 2 (bare false) [.code (classify a.1 a.2)] := by
  intro z hi hj h _; refine ⟨rfl,same _ _ _,bare false,h,id,?_⟩
  rcases ends with rfl|rfl
  · simpa [hi,hj,ne.symm] using (double ne (Or.inl rfl) role)
  · simpa [hi,hj,Finset.pair_comm j i] using (double ne (Or.inr rfl) role)

private theorem outside (ne : i ≠ j) :
    Script i j .outside true 11 1 1 1 1 (bare false) [.code (classify j i)] := by
  intro z hi hj h _; refine ⟨rfl,same _ _ _,bare false,h,id,?_⟩
  simp only [hi,hj,and_self,if_true]
  intro w _ _ _ _; have update := assign (i := i) (j := j) (Or.inr rfl) .outside w.store
  refine ⟨rfl,update.1,bare true,update.2,id,?_⟩
  exact participant ne (Or.inr rfl) (by simp)

end EulerianLE.WaveRules

namespace EulerianLE.WaveRules
open PairFrame PairScript
variable {d : ℕ} {i j : Fin d} {a : Fin d × Fin d} {R : Role} {n k l : ℕ}

private def fwd (i j : Fin d) (b : Code d (Store d)) : Code d (Store d) :=
  .consumeAt {i,j} fun p => .send (if p=i then j else i) b

private theorem probe {b : Code d (Store d)} (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i))
    (nr : R ≠ .root) (small : k+l < 2) (safe : R ≠ .outside → l = 0)
    (left : MayI R k l → Script i j R true n (k+1) l l (k+1) (bare false) [.code b])
    (right : MayJ R l l k → Script i j R true n k (l+1) (l+1) k (bare false) [.code b]) :
    Script i j R true (n+2) k l l k (bare false) [.code (fwd a.1 a.2 b)] := by
  have li : (if i = a.1 then a.2 else a.1) = j := by rcases ends with rfl|rfl <;> simp [ne]
  have lj : (if j = a.1 then a.2 else a.1) = i := by rcases ends with rfl|rfl <;> simp [ne.symm]
  intro z _ _ _ _; refine ⟨rfl,?_,?_,fun _ _ hk => by omega,?_,?_⟩
  · rcases ends with rfl|rfl <;> simp [or_comm]
  · rcases (show (k=0 ∧ l=0) ∨ (k=1 ∧ l=0) ∨ (k=0 ∧ l=1) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals cases R <;> simp [Wait,Goal] at nr safe ⊢
  · intro ok; refine ⟨?_,rfl,rfl,?_⟩
    · rcases ends with rfl|rfl <;> simp
    · change Script i j R true (n+1) (k+1) l l k (bare false) [.code (.send (if i = a.1 then a.2 else a.1) b)]
      rw [li]; intro w _ _ _ _; refine ⟨rfl,rfl,Or.inr ⟨rfl,?_,left ok.1⟩⟩
      intro co; have := safe co; refine ⟨by omega,by omega,fun x => (by omega),fun x => (by omega)⟩
  · intro ok; refine ⟨?_,rfl,rfl,?_⟩
    · rcases ends with rfl|rfl <;> simp
    · change Script i j R true (n+1) k (l+1) l k (bare false) [.code (.send (if j = a.1 then a.2 else a.1) b)]
      rw [lj]; intro w _ _ _ _; refine ⟨rfl,rfl,Or.inl ⟨rfl,?_,right ok.1⟩⟩
      intro co; have h := ok.1; rw [MayJ,if_neg co] at h; omega

theorem relayCore (ne : i ≠ j) (ends : a = (i,j) ∨ a = (j,i)) (role : R = .forward ∨ R = .reflector ∨ R = .backward) :
    Script i j R true 17 0 0 0 0 (bare false) [.code (relayBranch a)] := by
  change Script i j R true 17 0 0 0 0 (bare false) [.code (fwd a.1 a.2 (fwd a.1 a.2 (classify a.1 a.2)))]
  have nr : R ≠ .root := by rcases role with rfl|rfl|rfl <;> simp
  have co : R ≠ .outside := by rcases role with rfl|rfl|rfl <;> simp
  refine probe ne ends nr (by decide) (fun _ => rfl) (fun _ => ?_) (by simp [MayJ,co])
  exact probe ne ends nr (by decide) (fun _ => rfl) (fun _ => inside ne ends role) (by simp [MayJ,co])

theorem relayOutside (ne : i ≠ j) :
    Script i j .outside true 15 0 0 0 0 (bare false) [.code (relayBranch (j,i))] := by
  change Script i j .outside true 15 0 0 0 0 (bare false) [.code (fwd j i (fwd j i (classify j i)))]
  have ends : (j,i) = (i,j) ∨ (j,i) = (j,i) := Or.inr rfl
  refine probe ne ends (by decide) (by decide) (by simp) (fun _ => ?_) (fun _ => ?_)
  · exact probe ne ends (by decide) (by decide) (by simp) (by simp [MayI]) (fun _ => outside ne)
  · exact probe ne ends (by decide) (by decide) (by simp) (fun _ => outside ne) (by simp [MayJ])

end EulerianLE.WaveRules

namespace EulerianLE.WaveRules
open PairFrame
variable {d : ℕ} {i j p : Fin d} {R : Role} {relay : Bool} {q r s : Fin d → ℕ}
    {st st' : St d} {c z : Env d}

structure Cell (i j : Fin d) (R : Role) (relay : Bool) (q r s : Fin d → ℕ) (w : Store d) (st : St d) : Prop where
  paid : Paid R (r i) (r j) (s i) (s j)
  line : ∃ n b, Script i j R relay n (r i) (r j) (s i) (s j) b st ∧ b.Stored R i j w ∧ (b.peek = true → 0 < q i + q j)

structure Permit (i j : Fin d) (R : Role) (relay : Bool) (q r s : Fin d → ℕ) (w : Store d) : Prop where
  left : 0 < q i → MayI R (r i) (s i)
  right : 0 < q j → MayJ R (r j) (s i) (s j)
  bit : relay = true → 0 < q i + q j → 2 ≤ r i → Need R w

theorem move {q' r' s' : Fin d → ℕ} {v w : Store d} (h : Cell i j R relay q r s v st)
    (qi : q i ≤ q' i) (qj : q j ≤ q' j) (ri : r' i = r i) (rj : r' j = r j) (si : s' i = s i) (sj : s' j = s j)
    (oi : w.qout i = v.qout i ∧ w.qcls i = v.qcls i) (oj : w.qout j = v.qout j ∧ w.qcls j = v.qcls j) :
    Cell i j R relay q' r' s' w st := by
  obtain ⟨n,b,sc,ok,res⟩ := h.line
  refine ⟨by rw [ri,rj,si,sj]; exact h.paid,n,b,by rwa [ri,rj,si,sj],?_,fun e => (res e).trans_le (Nat.add_le_add qi qj)⟩
  simpa only [Mark.Stored,oi.1,oi.2,oj.1,oj.2] using ok

private theorem observe (h : Cell i j R relay q r s c.store st) (sig : c.sig = s) (ok : Permit i j R relay q r s c.store) :
    ∃ n b, Rule i j R relay (Script i j R relay n) (r i) (r j) (s i) (s j) b c (bstep c st) ∧
    b.Stored R i j c.store ∧ (b.peek = true → 0 < q i + q j) := by
  obtain ⟨n,b,sc,holds,res⟩ := h.line
  cases n with
  | zero => obtain ⟨rfl,v⟩ := sc; exact ⟨0,b,v,holds,res⟩
  | succ n => exact ⟨n,b,sc c (congrFun sig _) (congrFun sig _) holds (fun rel e => ok.bit rel (res e)),holds,res⟩

theorem tau (h : Cell i j R relay q r s c.store st) (sig : c.sig = s) (ok : Permit i j R relay q r s c.store)
    (eq : bstep c st = .tau z st') : Unchanged R i j c.store z.store ∧ z.sig = s ∧ Cell i j R relay q r s z.store st' := by
  obtain ⟨n,b,row,_,res⟩ := observe h sig ok; rw [eq] at row
  obtain ⟨e,fr,a,hold,keep,sc⟩ := row
  exact ⟨fr,e.trans sig,h.paid,n,a,sc,hold,fun k => res (keep k)⟩

theorem send (ne : i ≠ j) (h : Cell i j R relay q r s c.store st) (sig : c.sig = s) (ok : Permit i j R relay q r s c.store)
    (eq : bstep c st = .send p z st') : (p = i ∨ p = j) ∧ z.store = c.store ∧ z.sig = Function.update s p (s p + 1) ∧
      Cell i j R relay q r (Function.update s p (s p + 1)) z.store st' := by
  obtain ⟨n,b,row,hold,res⟩ := observe h sig ok; rw [eq] at row
  obtain ⟨store,e,left|right⟩ := row
  · obtain ⟨rfl,pay,sc⟩ := left
    exact ⟨Or.inl rfl,store,by rw [e,sig],by simpa [ne.symm] using pay,n,b,by simpa [ne.symm] using sc,by rw [store]; exact hold,res⟩
  · obtain ⟨rfl,pay,sc⟩ := right
    exact ⟨Or.inr rfl,store,by rw [e,sig],by simpa [ne] using pay,n,b,by simpa [ne] using sc,by rw [store]; exact hold,res⟩

private theorem more {k l k' l' u v} (b : Paid R k l u v) (ik : k ≤ k') (jl : l ≤ l') : Paid R k' l' u v := by
  intro co; obtain ⟨a,c,e,f⟩ := b co; refine ⟨a,c,?_,?_⟩
  · intro hu; specialize e hu; split at e <;> split <;> first | contradiction | omega
  · intro hv nr; specialize f hv nr; split at f <;> split <;> first | contradiction | omega

theorem test {g f} (ne : i ≠ j) (h : Cell i j R relay q r s c.store st) (sig : c.sig = s) (ok : Permit i j R relay q r s c.store)
    (eq : bstep c st = .block g f) (mem : p ∈ g.ports) (pos : 0 < q p) :
    (p = i ∨ p = j) ∧ (f p).1.store = c.store ∧ (f p).1.sig = s ∧
      Cell i j R relay (if g.take then Function.update q p (q p-1) else q)
        (if g.take then Function.update r p (r p+1) else r) s (f p).1.store (f p).2 := by
  obtain ⟨n,b,row,hold,_⟩ := observe h sig ok; rw [eq] at row
  obtain ⟨_,ports,_,_,l,rgt⟩ := row
  have mono (x) : r x ≤ (if g.take then Function.update r p (r p+1) else r) x := by
    cases g.take <;> simp [Function.update]; split <;> simp_all
  rcases ports _ mem with rfl|rfl
  · obtain ⟨_,store,e,sc⟩ := l ⟨ok.left pos,Or.inr mem⟩
    refine ⟨Or.inl rfl,store,e.trans sig,more h.paid (mono _) (mono _),n,{b with peek := !g.take},?_,?_,?_⟩
    · cases ht : g.take <;> simp [ht,ne.symm] at sc ⊢ <;> exact sc
    · rw [store]; exact hold
    · cases g.take <;> simp <;> omega
  · obtain ⟨_,store,e,sc⟩ := rgt ⟨ok.right pos,Or.inr mem⟩
    refine ⟨Or.inr rfl,store,e.trans sig,more h.paid (mono _) (mono _),n,{b with peek := !g.take},?_,?_,?_⟩
    · cases ht : g.take <;> simp [ht,ne] at sc ⊢ <;> exact sc
    · rw [store]; exact hold
    · cases g.take <;> simp <;> omega

end EulerianLE.WaveRules

namespace EulerianLE.WaveRules
open PairFrame
variable {d : ℕ} {i j : Fin d} {R : Role} {relay : Bool} {q r s : Fin d → ℕ}
    {st : St d} {c : Env d}

structure Closed (R : Role) (k l u v a b : ℕ) : Prop where
  root : R = .root → 2 < v
  left : R ≠ .outside → R ≠ .reflector → 2 < a+k → 2 < v
  right : R ≠ .outside → R ≠ .reflector → 0 < b+l → 0 < u
  front : R = .reflector → 2 < a+k → 0 < u
  back : R = .reflector → 0 < b+l → 2 < v
  consumed : R ≠ .outside → 2 < a+k → 0 < b+l → k = 3 ∧ l = 1

private theorem closed {k l u v} (done : Goal R k l u v) (a b : ℕ) : Closed R k l u v a b := by
  cases R <;> simp [Goal] at done <;> constructor <;> intros <;> first | contradiction | omega

private theorem waitClosed {k l u v} (wait : Wait R k l u v) (a b : ℕ)
    (empty : R ≠ .outside → a = 0 ∧ b = 0) (cap : R ≠ .outside → k ≤ 3 ∧ l ≤ 1) : Closed R k l u v a b := by
  have next := wait.2
  constructor
  · rintro rfl; exact (next (by decide)).1 rfl
  · intro co ne full; rw [(empty co).1,zero_add] at full; exact (next co).2.2.1 full ne
  · intro co ne full; rw [(empty co).2,zero_add] at full; exact (next co).2.1 full ne
  · rintro rfl hit; have co : Role.reflector ≠ .outside := by decide
    rw [(empty co).1,zero_add] at hit; exact ((next co).2.2.2 rfl).1 hit
  · rintro rfl hit; have co : Role.reflector ≠ .outside := by decide
    rw [(empty co).2,zero_add] at hit; exact ((next co).2.2.2 rfl).2 hit
  · intro co; obtain ⟨ea,eb⟩ := empty co; obtain ⟨ka,lb⟩ := cap co; omega

theorem idle (h : Cell i j R relay q r s c.store st) (sig : c.sig = s) (ok : Permit i j R relay q r s c.store)
    (cap : R ≠ .outside → r i ≤ 3 ∧ r j ≤ 1)
    (off : bstep c st = .finished ∨ ∃ g f, bstep c st = .block g f ∧ ∀ p ∈ g.ports, q p < max g.need 1) :
    Closed R (r i) (r j) (s i) (s j) (q i) (q j) ∧
    (relay = true → R ≠ .outside → 2 ≤ r i → c.store.qcls i = .nonCounting ∧ c.store.qcls j = .nonCounting) ∧
    (Goal R (r i) (r j) (s i) (s j) → bstep c st = .finished) := by
  obtain ⟨n,b,row,store,_⟩ := observe h sig ok
  have cls (co : R ≠ .outside) (e : b.cls = true) : c.store.qcls i = .nonCounting ∧ c.store.qcls j = .nonCounting := by
    have v := store.2.1 e; cases R <;> first | contradiction | exact v
  rcases off with e|⟨g,f,e,absent⟩
  · rw [e] at row; exact ⟨closed row.1 _ _,fun rel co _ => cls co (row.2.2 rel),fun _ => e⟩
  · rw [e] at row; obtain ⟨need,_,wait,cl,l,r⟩ := row
    refine ⟨waitClosed wait _ _ ?_ cap,fun rel co k => cls co (cl rel co k),fun v => (wait.1 v).elim⟩
    intro co; rw [need] at absent
    constructor
    · by_contra! pos; have := absent i (l ⟨ok.left (by omega),Or.inl co⟩).1; omega
    · by_contra! pos; have := absent j (r ⟨ok.right (by omega),Or.inl co⟩).1; omega

end EulerianLE.WaveRules

namespace EulerianLE.WaveRules
open PairFrame ChunkParallel
variable {d : ℕ}
abbrev Pair (d : ℕ) := Fin d × Fin d
structure Plan (d : ℕ) where
  pairs : Pairs d
  relay : Bool
  incoming : Pair d → Fin d
  outgoing : Pair d → Fin d
  role : Pair d → Role
  perm : IsPairing pairs
  sides : ∀ a ∈ pairs, a = (incoming a,outgoing a) ∨ a = (outgoing a,incoming a)
  diff : ∀ a ∈ pairs, incoming a ≠ outgoing a

variable {L : Plan d} {q r s : Fin d → ℕ} {c z : Env d} {bs : List (St d)} {n : ℕ}

structure Group (L : Plan d) (q r s : Fin d → ℕ) (c : Env d) (bs : List (St d)) : Prop where
  sig : c.sig = s
  pi : c.store.pi = L.pairs
  len : bs.length = L.pairs.length
  rows : ∀ (n : ℕ) a, L.pairs[n]? = some a → ∃ u, bs[n]? = some u ∧
    Cell (L.incoming a) (L.outgoing a) (L.role a) L.relay q r s c.store u

theorem atPick {u : St d} (h : Group L q r s c bs) (sel : bs[n]? = some u) :
    ∃ a, L.pairs[n]? = some a ∧ Cell (L.incoming a) (L.outgoing a) (L.role a) L.relay q r s c.store u := by
  have small : n < L.pairs.length := h.len ▸ (List.getElem?_eq_some_iff.mp sel).choose
  have e := List.getElem?_eq_getElem small
  obtain ⟨v,eq,row⟩ := h.rows _ _ e; rw [sel] at eq; cases eq; exact ⟨_,e,row⟩

private theorem separate {k : ℕ} {a b : Pair d} (ha : L.pairs[n]? = some a) (hb : L.pairs[k]? = some b) (ne : k ≠ n) :
    L.incoming b ≠ L.incoming a ∧ L.incoming b ≠ L.outgoing a ∧
    L.outgoing b ≠ L.incoming a ∧ L.outgoing b ≠ L.outgoing a := by
  have aa := L.sides a (List.mem_of_getElem? ha); have bb := L.sides b (List.mem_of_getElem? hb)
  obtain ⟨u,v⟩ := b
  have eq := PairFocus.separated (L.perm.nodup_iff.mpr (List.nodup_finRange _)) hb ha ne.symm
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at eq
  grind

theorem give {q' : Fin d → ℕ} (h : Group L q r s c bs) (mono : ∀ i, q i ≤ q' i) : Group L q' r s c bs := by
  refine ⟨h.sig,h.pi,h.len,?_⟩; intro k b hb
  obtain ⟨u,e,row⟩ := h.rows k b hb
  exact ⟨u,e,move row (mono _) (mono _) rfl rfl rfl rfl ⟨rfl,rfl⟩ ⟨rfl,rfl⟩⟩

private theorem changeOne {a : Pair d} {v : St d} {q' r' s' : Fin d → ℕ} (h : Group L q r s c bs)
    (ha : L.pairs[n]? = some a) (fr : Unchanged (L.role a) (L.incoming a) (L.outgoing a) c.store z.store) (sig : z.sig = s')
    (away : ∀ p, p ≠ L.incoming a → p ≠ L.outgoing a → q p ≤ q' p ∧ r' p = r p ∧ s' p = s p)
    (here : Cell (L.incoming a) (L.outgoing a) (L.role a) L.relay q' r' s' z.store v) :
    Group L q' r' s' z (bs.set n v) := by
  refine ⟨sig,fr.1.trans h.pi,by simp [h.len],?_⟩; intro k b hb
  obtain ⟨u,sel,row⟩ := h.rows k b hb
  by_cases e : k = n
  · subst k; rw [ha] at hb; cases hb
    exact ⟨v,by simp [(List.getElem?_eq_some_iff.mp sel).choose],here⟩
  · obtain ⟨ii,ij,ji,jj⟩ := separate ha hb e
    obtain ⟨qi,ri,si⟩ := away _ ii ij
    exact ⟨u,by simpa [List.getElem?_set,e,Ne.symm e] using sel,move row qi (away _ ji jj).1 ri (away _ ji jj).2.1 si (away _ ji jj).2.2 (fr.2.2.2 _ ii ij) (fr.2.2.2 _ ji jj)⟩

def FrameOK (L : Plan d) (v w : Store d) := w.result = v.result ∧
  ((∀ a ∈ L.pairs, L.role a ≠ .outside) → ∀ p, v.qcls p = .nonCounting → w.qcls p = .nonCounting)

theorem reflFrame (L : Plan d) (v : Store d) : FrameOK L v v := ⟨rfl,fun _ _ => id⟩

abbrev Pass (L : Plan d) (q r s : Fin d → ℕ) (v : Store d) :=
  ∀ a ∈ L.pairs, Permit (L.incoming a) (L.outgoing a) (L.role a) L.relay q r s v

theorem updateTau {v : St d} (h : Group L q r s c bs) (pass : Pass L q r s c.store) (pick : Pick c bs n (.tau z v)) :
    FrameOK L c.store z.store ∧ Group L q r s z (bs.set n v) := by
  obtain ⟨u,sel,eq⟩ := pick; obtain ⟨a,ha,row⟩ := atPick h sel
  have mem := List.mem_of_getElem? ha
  obtain ⟨fr,sig,next⟩ := tau row h.sig (pass a mem) eq
  refine ⟨⟨fr.2.1,?_⟩,changeOne h ha fr sig (fun _ _ _ => ⟨le_rfl,rfl,rfl⟩) next⟩
  intro core p prev; rcases fr.2.2.1 p with e|e
  · exact e.trans prev
  · have co := core a mem; rw [e]; cases h : L.role a <;> first | rfl | contradiction

theorem updateSend {v : St d} {p} (h : Group L q r s c bs) (pass : Pass L q r s c.store) (pick : Pick c bs n (.send p z v)) :
    FrameOK L c.store z.store ∧ Group L q r (Function.update s p (s p+1)) z (bs.set n v) := by
  obtain ⟨u,sel,eq⟩ := pick; obtain ⟨a,ha,row⟩ := atPick h sel
  have mem := List.mem_of_getElem? ha
  obtain ⟨side,store,sig,next⟩ := send (L.diff a mem) row h.sig (pass a mem) eq
  refine ⟨by rw [store]; exact reflFrame _ _,changeOne h ha (by rw [store]; exact same _ _ _) sig ?_ next⟩
  intro x ni nj; have ne : x ≠ p := by rcases side with rfl|rfl <;> assumption
  exact ⟨le_rfl,rfl,Function.update_of_ne ne _ _⟩

theorem updateTest {g f p} (h : Group L q r s c bs) (pass : Pass L q r s c.store)
    (pick : Pick c bs n (.block g f)) (mem : p ∈ g.ports) (pos : 0 < q p) :
    FrameOK L c.store (f p).1.store ∧ Group L (if g.take then Function.update q p (q p-1) else q)
      (if g.take then Function.update r p (r p+1) else r) s (f p).1 (bs.set n (f p).2) := by
  obtain ⟨u,sel,eq⟩ := pick; obtain ⟨a,ha,row⟩ := atPick h sel
  have ha' := List.mem_of_getElem? ha
  obtain ⟨side,store,sig,next⟩ := test (L.diff a ha') row h.sig (pass a ha') eq mem pos
  refine ⟨by rw [store]; exact reflFrame _ _,changeOne h ha (by rw [store]; exact same _ _ _) sig ?_ next⟩
  intro x ni nj; have ne : x ≠ p := by rcases side with rfl|rfl <;> assumption
  cases g.take <;> simp [ne]

end EulerianLE.WaveRules

namespace EulerianLE.WaveRules
open PairFrame ChunkParallel BranchProgress
variable {d : ℕ} {L : Plan d} {code : Code d (Store d)} {x : ChunkIO d}

abbrev Machine (code : Code d (Store d)) (x : ChunkIO d) := code.prog (Store.fresh x) PairParallel.Out
variable {c z : LConfig (Machine code x)} {ctx : Env d} {bs : List (St d)} {main : St d}

def Counts (L : Plan d) (s r : Fin d → ℕ) := ∀ a ∈ L.pairs,
  Goal (L.role a) (r (L.incoming a)) (r (L.outgoing a)) (s (L.incoming a)) (s (L.outgoing a))

def Signed (L : Plan d) (ctx : Env d) := ctx.store.pi = L.pairs ∧ ∀ a ∈ L.pairs,
  ctx.store.qout a.1 = some (.one (L.role a).bit) ∧ (L.relay = true → ctx.store.qcls a.1 = (L.role a).cls)

theorem join (h : Group L c.queue c.consumed c.sent ctx bs) (pass : Pass L c.queue c.consumed c.sent ctx.store)
    (empty : ∀ u ∈ bs, u = []) : Counts L c.sent c.consumed ∧ Signed L ctx := by
  have done (a) (ha : a ∈ L.pairs) :
      Goal (L.role a) (c.consumed (L.incoming a)) (c.consumed (L.outgoing a)) (c.sent (L.incoming a)) (c.sent (L.outgoing a)) ∧
      ctx.store.qout a.1 = some (.one (L.role a).bit) ∧ (L.relay = true → ctx.store.qcls a.1 = (L.role a).cls) := by
    obtain ⟨n,lt,eq⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨u,sel,row⟩ := h.rows n a (by simp [lt,eq]); obtain rfl := empty u (List.mem_of_getElem? sel)
    obtain ⟨_,_,rule,store,_⟩ := observe row h.sig (pass a ha)
    change Goal _ _ _ _ _ ∧ _ at rule
    obtain ⟨goal,post,cls⟩ := rule
    obtain ⟨oi,oj⟩ := store.2.2 post
    rcases L.sides a ha with e|e
    · have p := congrArg Prod.fst e; change a.1 = L.incoming a at p
      exact ⟨goal,by rw [p]; exact oi,fun r => by rw [p]; exact (store.2.1 (cls r)).1⟩
    · have p := congrArg Prod.fst e; change a.1 = L.outgoing a at p
      exact ⟨goal,by rw [p]; exact oj,fun r => by rw [p]; exact (store.2.1 (cls r)).2⟩
  exact ⟨fun a ha => (done a ha).1,h.pi,fun a ha => (done a ha).2⟩

theorem advance {N} (hs : c.status = .running ⟨ctx,main,some bs⟩)
    (h : Group L c.queue c.consumed c.sent ctx bs) (pass : Pass L c.queue c.consumed c.sent ctx.store)
    (cap : Capacity bs N) (op : c.opStep = some z) :
    (z.status = .running ⟨ctx,main,none⟩ ∧ Counts L z.sent z.consumed ∧ Signed L ctx) ∨
    ∃ M < N, ∃ ctx' bs', z.status = .running ⟨ctx',main,some bs'⟩ ∧ FrameOK L ctx.store ctx'.store ∧
      Group L z.queue z.consumed z.sent ctx' bs' ∧ Capacity bs' M := by
  let st : (Machine code x).State := ⟨ctx,main,some bs⟩
  change c.status = .running st at hs
  have ins : Dispatch ctx main bs PairParallel.Out ((Machine code x).step st) := dispatch ..
  have next := BranchProgress.advance (code := code) (s₀ := Store.fresh x) (out := PairParallel.Out) cap hs op
  simp only [LConfig.opStep,hs] at op; generalize hi : (Machine code x).step st = instr at ins op
  cases ins with
  | join empty => cases Option.some.inj op; exact Or.inl ⟨rfl,join h pass empty⟩
  | halt _ _ => cases Option.some.inj op; rcases next with h|⟨_,_,_,_,h,_⟩ <;> cases h
  | tau a w t pick =>
    obtain ⟨m,lt,cap'⟩ := tauLess cap pick; obtain ⟨fr,y⟩ := updateTau h pass pick
    cases Option.some.inj op; exact Or.inr ⟨m,lt,w,_,rfl,fr,y,cap'⟩
  | send a p w t pick =>
    obtain ⟨m,lt,cap'⟩ := sendLess cap pick; obtain ⟨fr,y⟩ := updateSend h pass pick
    cases Option.some.inj op; exact Or.inr ⟨m,lt,w,_,rfl,fr,y,cap'⟩
  | test gs sc _ win =>
    cases hf : fireFrom c.queue gs 0 with
    | none => simp [hf] at op
    | some triple =>
      obtain ⟨u,g,p⟩ := triple; obtain ⟨mem,a,f,pick,hsc⟩ := win _ _ _ _ hf
      obtain ⟨m,lt,cap'⟩ := testLess cap pick mem
      obtain ⟨fr,y⟩ := updateTest h pass pick mem (PairParallel.positive hf)
      cases ht : g.take <;> simp [hf,ht,hsc] at op <;> subst z <;> right <;> refine ⟨m,lt,_,_,rfl,fr,?_,cap'⟩ <;>
        simpa [ht] using y

def Caps (L : Plan d) (r : Fin d → ℕ) := ∀ a ∈ L.pairs, L.role a ≠ .outside →
  r (L.incoming a) ≤ 3 ∧ r (L.outgoing a) ≤ 1

def Settled (L : Plan d) (q r s : Fin d → ℕ) := ∀ a ∈ L.pairs,
  Closed (L.role a) (r (L.incoming a)) (r (L.outgoing a)) (s (L.incoming a)) (s (L.outgoing a))
    (q (L.incoming a)) (q (L.outgoing a))

def Plain (L : Plan d) := ∀ a ∈ L.pairs, L.role a ≠ .outside

theorem stopped (hs : c.status = .running ⟨ctx,main,some bs⟩)
    (h : Group L c.queue c.consumed c.sent ctx bs) (pass : Pass L c.queue c.consumed c.sent ctx.store)
    (cap : Caps L c.consumed) (off : c.enabled = false) :
    Settled L c.queue c.consumed c.sent ∧
    (L.relay = true → Plain L → (∀ a ∈ L.pairs, 2 ≤ c.consumed (L.incoming a)) → ∀ p, ctx.store.qcls p = .nonCounting) ∧
    ¬ Counts L c.sent c.consumed := by
  simp only [LConfig.enabled,hs] at off
  cases ins : (Machine code x).step ⟨ctx,main,some bs⟩ <;> rw [ins] at off <;> try contradiction
  rename_i gs fl sc
  change RunState.step PairParallel.Out ⟨ctx,main,some bs⟩ = .test gs fl sc at ins
  have rows (a) (ha : a ∈ L.pairs) :
      Closed (L.role a) (c.consumed (L.incoming a)) (c.consumed (L.outgoing a)) (c.sent (L.incoming a)) (c.sent (L.outgoing a))
        (c.queue (L.incoming a)) (c.queue (L.outgoing a)) ∧
      (L.relay = true → L.role a ≠ .outside → 2 ≤ c.consumed (L.incoming a) →
        ctx.store.qcls (L.incoming a) = .nonCounting ∧ ctx.store.qcls (L.outgoing a) = .nonCounting) := by
    obtain ⟨n,lt,eq⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨u,sel,row⟩ := h.rows n a (by simp [lt,eq])
    have blocked : bstep ctx u = .finished ∨ ∃ g f, bstep ctx u = .block g f ∧ ∀ p ∈ g.ports, c.queue p < max g.need 1 := by
      by_cases done : bstep ctx u = .finished
      · exact Or.inl done
      obtain ⟨g,f,eq,hg⟩ := testCovers ins (show Pick ctx bs n (bstep ctx u) from ⟨u,sel,rfl⟩) done
      right; refine ⟨g,f,eq,?_⟩; intro p mem; by_contra! full
      have hit := readyGuard g hg c.queue p mem full 0
      cases he : fireFrom c.queue gs 0 with
      | none => contradiction
      | some _ => simp [he] at off
    obtain ⟨st,cls,_⟩ := idle row h.sig (pass a ha) (cap a ha) blocked
    exact ⟨st,cls⟩
  refine ⟨fun a ha => (rows a ha).1,?_,?_⟩
  · intro rel plain all p
    obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp (L.perm.mem_iff.mpr (List.mem_finRange p))
    obtain ⟨left,right⟩ := (rows a ha).2 rel (plain a ha) (all a ha)
    have sides := L.sides a ha; simp at hp; grind
  · intro full
    obtain ⟨g,_,a,f,u,sel,eq⟩ := waiting ctx main bs PairParallel.Out ins
    obtain ⟨b,hb,row⟩ := atPick h sel
    have mem := List.mem_of_getElem? hb
    obtain ⟨_,_,r,_⟩ := observe row h.sig (pass b mem); rw [eq] at r
    exact r.2.2.1.1 (full b mem)

end EulerianLE.WaveRules

namespace EulerianLE.WaveRules
open PairFrame ChunkParallel BranchProgress
variable {d : ℕ} {L : Plan d} {code : Code d (Store d)} {x : ChunkIO d}

abbrev Text (d : ℕ) := Code d (Store d)
abbrev State (d : ℕ) := RunState d (Store d)

def spliceAt (L : Plan d) : Pairs d :=
  match L.pairs.find? (fun a => (L.role a).bit), L.pairs.find? (fun a => decide ((L.role a).cls = .counting)) with
  | some w, some cp => splice L.pairs w cp
  | _, _ => L.pairs

def output (L : Plan d) : ChunkIO d := (.none,if L.relay then spliceAt L else L.pairs)

private def checkLast : Text d := .get fun c => if c.store.cgl then .set (fun s => {s with result := .leader}) .halt else .done
private def relayLast : Text d := .get fun c => if c.store.term then .set (fun s => {s with result := .nonLeader}) .halt else .done
private def exitCode (relay : Bool) : Text d := if relay then .set afterRelay relayLast
  else .set (fun s => {s with cgl := allZero s}) checkLast

private theorem agree {α : Type} {f g : α → Bool} (as : List α) (e : ∀ a ∈ as, f a = g a) : as.find? f = as.find? g := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [List.find?_cons,e a List.mem_cons_self,ih (fun z h => e z (List.mem_cons_of_mem _ h))]

private theorem noZero {ctx : Env d} (sign : Signed L ctx) (nonempty : L.pairs ≠ []) : allZero ctx.store = false := by
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ nonempty
  apply Bool.eq_false_iff.mpr; intro all
  have yes := List.all_eq_true.mp all a (by rw [sign.1]; exact ha)
  simp [(sign.2 a ha).1] at yes

private theorem relayResult {ctx : Env d} (sign : Signed L ctx) (rel : L.relay = true) (ne : L.pairs ≠ []) :
    afterRelay ctx.store = {ctx.store with pi := spliceAt L, term := false} := by
  have wit : L.pairs.find? (fun a => decide (ctx.store.qout a.1 = some (.one true))) = L.pairs.find? (fun a => (L.role a).bit) := by
    apply agree; intro a ha; simp [(sign.2 a ha).1]
  have count : L.pairs.find? (fun a => decide (ctx.store.qcls a.1 = .counting)) =
      L.pairs.find? (fun a => decide ((L.role a).cls = .counting)) := by
    apply agree; intro a ha; simp [(sign.2 a ha).2 rel]
  unfold afterRelay spliceAt; rw [noZero sign ne,sign.1,wit,count]
  split <;> simp [sign.1] <;> grind

inductive Tail (L : Plan d) : State d → ℕ → Prop where
  | empty (ctx : Env d) (ok : PairParallel.Out ctx = output L) : Tail L ⟨ctx,[],none⟩ 1
  | tau {st z n} (op : RunState.step PairParallel.Out st = .tau z) (next : Tail L z n) : Tail L st (n+1)

private theorem tail {ctx : Env d} (sign : Signed L ctx) (fresh : ctx.store.result = .none) (ne : L.pairs ≠ []) :
    Tail L ⟨ctx,[.code (exitCode L.relay)],none⟩ 4 := by
  cases eq : L.relay with
  | false =>
    let w : Env d := {ctx with store := {ctx.store with cgl := false}}
    refine .tau (z := ⟨w,[.code checkLast],none⟩) ?_ (.tau (z := ⟨w,[.code .done],none⟩) rfl
      (.tau (z := ⟨w,[],none⟩) rfl (.empty _ ?_)))
    · simp [RunState.step,bstep,exitCode,w,noZero sign ne]
    · simp [PairParallel.Out,w,output,eq,fresh,sign.1]
  | true =>
    let w : Env d := {ctx with store := {ctx.store with pi := spliceAt L, term := false}}
    refine .tau (z := ⟨w,[.code relayLast],none⟩) ?_ (.tau (z := ⟨w,[.code .done],none⟩) rfl
      (.tau (z := ⟨w,[],none⟩) rfl (.empty _ ?_)))
    · simp [RunState.step,bstep,exitCode,w,relayResult sign eq ne]
    · simp [PairParallel.Out,w,output,eq,fresh]

def Debt (L : Plan d) (s r : Fin d → ℕ) := ∀ a ∈ L.pairs,
  Paid (L.role a) (r (L.incoming a)) (r (L.outgoing a)) (s (L.incoming a)) (s (L.outgoing a))

def Clear (L : Plan d) (ctx : Env d) := L.relay = true → Plain L → ∀ p, ctx.store.qcls p = .nonCounting

def Early (L : Plan d) (sealed : Bool) := sealed = true → L.relay = true → ¬ Plain L

inductive Start (L : Plan d) (s r : Fin d → ℕ) : State d → ℕ → Prop where
  | fork {st} (ctx : Env d) (bs : List (St d)) {n} (cap : Capacity bs n)
      (op : RunState.step PairParallel.Out st = .tau ⟨ctx,[.code (exitCode L.relay)],some bs⟩)
      (fresh : ctx.store.result = .none) (start : ∀ q, Group L q r s ctx bs) : Start L s r st (n+6)
  | tau {st z n} (op : RunState.step PairParallel.Out st = .tau z) (next : Start L s r z n) : Start L s r st (n+1)

inductive Stage (L : Plan d) (sealed : Bool) (c : LConfig (Machine code x)) : ℕ → Prop where
  | asleep {n} (hs : c.status = .asleep) (no : Early L sealed) (zero : ∀ i, c.consumed i = 0) (debt : Debt L c.sent c.consumed)
      (start : Start L c.sent c.consumed (Machine code x).init n) : Stage L sealed c 0
  | pre {st n} (hs : c.status = .running st) (debt : Debt L c.sent c.consumed)
      (no : Early L sealed) (start : Start L c.sent c.consumed st n) : Stage L sealed c n
  | par {ctx bs n} (hs : c.status = .running ⟨ctx,[.code (exitCode L.relay)],some bs⟩)
      (h : Group L c.queue c.consumed c.sent ctx bs) (ok : sealed = true → Clear L ctx)
      (fresh : ctx.store.result = .none) (cap : Capacity bs n) : Stage L sealed c (n+5)
  | exit {st n} (hs : c.status = .running st) (cnt : Counts L c.sent c.consumed) (tail : Tail L st n) : Stage L sealed c n
  | done (hs : c.status = .completed (output L)) (cnt : Counts L c.sent c.consumed) : Stage L sealed c 0

end EulerianLE.WaveRules

namespace EulerianLE.WaveRules
open PairFrame ChunkParallel BranchProgress
variable {d : ℕ} {L : Plan d} {code : Code d (Store d)} {x : ChunkIO d}
    {c z : LConfig (Machine code x)} {N : ℕ} {sealed : Bool}

structure Safe (L : Plan d) (sealed : Bool) (c : LConfig (Machine code x)) : Prop where
  nonempty : L.pairs ≠ []
  forward : ∀ a ∈ L.pairs, L.role a = .forward → Plain L
  witness : ∀ a ∈ L.pairs, L.role a = .reflector → ¬ Plain L
  cap : Caps L c.consumed
  pre : sealed = false → ∀ a ∈ L.pairs, L.role a ≠ .outside →
    c.queue (L.incoming a) + c.queue (L.outgoing a) + c.consumed (L.incoming a) ≤ 2
  i : ∀ a ∈ L.pairs, 0 < c.queue (L.incoming a) → MayI (L.role a) (c.consumed (L.incoming a)) (c.sent (L.incoming a))
  j : ∀ a ∈ L.pairs, 0 < c.queue (L.outgoing a) → MayJ (L.role a) (c.consumed (L.outgoing a)) (c.sent (L.incoming a)) (c.sent (L.outgoing a))

private theorem permits {ctx bs} (safe : Safe L sealed c) (g : Group L c.queue c.consumed c.sent ctx bs)
    (ok : sealed = true → Clear L ctx) : Pass L c.queue c.consumed c.sent ctx.store := by
  intro a ha; refine ⟨safe.i a ha,safe.j a ha,?_⟩; intro relay pos high
  have ready (co : L.role a ≠ .outside) : sealed = true := by
    cases e : sealed
    · have := safe.pre e a ha co; omega
    · rfl
  constructor
  · intro e; have clear := ok (ready (by simp [e])) relay (safe.forward a ha e)
    apply List.any_eq_false.mpr; intro b _; simp [clear]
  · intro e; have mixed := safe.witness a ha e
    unfold Plain at mixed; push Not at mixed
    obtain ⟨b,hb,rb⟩ := mixed; obtain ⟨n,lt,eq⟩ := List.mem_iff_getElem.mp hb
    obtain ⟨u,_,row⟩ := g.rows n b (by simp [lt,eq])
    obtain ⟨_,_,_,store,_⟩ := row.line
    obtain ⟨i,j⟩ := store.1 rb
    apply List.any_eq_true.mpr; refine ⟨b,by rwa [g.pi],decide_eq_true ?_⟩
    have side := L.sides b hb; grind

theorem step (h : Stage L sealed c N) (safe : Safe L sealed c) (op : c.opStep = some z) :
    ∃ M < N, Stage L sealed z M := by
  cases h with
  | asleep hs _ _ _ _ | done hs _ => simp [LConfig.opStep,hs] at op
  | pre hs debt no start =>
    rw [LConfig.opStep,hs] at op
    cases start with
    | tau ins next =>
      simp only [Machine,Code.prog,ins] at op; cases Option.some.inj op
      exact ⟨_,Nat.lt_succ_self _,.pre rfl debt no next⟩
    | fork ctx bs cap ins fresh group =>
      simp only [Machine,Code.prog,ins] at op; cases Option.some.inj op
      exact ⟨_,Nat.lt_succ_self _,.par rfl (group _) (fun e r p => (no e r p).elim) fresh cap⟩
  | par hs g ok fresh cap =>
    rcases advance hs g (permits safe g ok) cap op with ⟨eq,cnt,sign⟩ | ⟨m,lt,w,b,eq,fr,g',cap'⟩
    · exact ⟨4,by omega,.exit eq cnt (tail sign fresh safe.nonempty)⟩
    · exact ⟨m+5,by omega,.par eq g' (fun e r p i => fr.2 p i (ok e r p i)) (fr.1.trans fresh) cap'⟩
  | exit hs cnt last =>
    rw [LConfig.opStep,hs] at op
    cases last with
    | tau ins next =>
      simp only [Machine,Code.prog,ins] at op; cases Option.some.inj op
      exact ⟨_,Nat.lt_succ_self _,.exit rfl cnt next⟩
    | empty ctx ans =>
      change some _ = some z at op; cases Option.some.inj op
      exact ⟨0,by decide,.done (by simp [Machine,Code.prog,RunState.step,bstep,ans]) cnt⟩

theorem stable (h : Stage L sealed c N) (safe : Safe L sealed c) (op : LStep _ c z) : ∃ M, Stage L sealed z M := by
  cases op with
  | op _ eq => obtain ⟨m,_,h⟩ := step h safe eq; exact ⟨m,h⟩
  | deliver p _ =>
    cases h with
    | asleep hs no zero debt st => exact ⟨_,.asleep hs no zero debt st⟩
    | pre hs debt no st => exact ⟨_,.pre hs debt no st⟩
    | par hs g ok fresh cap =>
      refine ⟨_,.par hs (give g ?_) ok fresh cap⟩
      intro i; change c.queue i ≤ Function.update c.queue p (c.queue p + 1) i
      by_cases e : i = p <;> simp [e]
    | exit hs cnt tail => exact ⟨_,.exit hs cnt tail⟩
    | done hs cnt => exact ⟨_,.done hs cnt⟩
  | wake hw =>
    cases h with
    | asleep _ no _ debt st => exact ⟨_,.pre rfl debt no st⟩
    | _ => simp_all

theorem debt (h : Stage L sealed c N) : Debt L c.sent c.consumed := by
  cases h with
  | asleep _ _ _ b _ | pre _ b _ _ => exact b
  | par _ g _ _ _ =>
    intro a ha; obtain ⟨n,lt,eq⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨_,_,row⟩ := g.rows n a (by simp [lt,eq]); exact row.paid
  | exit _ cnt _ | done _ cnt =>
    intro a ha; have yes := cnt a ha; cases e : L.role a <;> simp [e,Goal,Paid] at yes ⊢ <;> omega

theorem initialOff (h : Stage L false c N) (small : Safe L false c) (off : c.enabled = false)
    (two : ∀ a ∈ L.pairs, L.role a ≠ .outside → 2 ≤ c.consumed (L.incoming a)) : Stage L true c N := by
  cases h with
  | asleep hs _ zero debt start =>
    refine .asleep hs ?_ zero debt start; intro _ _ plain
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ small.nonempty
    have := two a ha (plain a ha); rw [zero] at this; omega
  | pre hs _ _ start =>
    rw [LConfig.enabled,hs] at off
    cases start with
    | fork _ _ _ ins _ _ | tau ins _ => simp [Machine,Code.prog,ins] at off
  | par hs g ok fresh cap =>
    refine .par hs g ?_ fresh cap; intro _ rel plain
    exact (stopped hs g (permits small g ok) small.cap off).2.1 rel plain (fun a ha => two a ha (plain _ ha))
  | exit hs cnt tail => exact .exit hs cnt tail
  | done hs cnt => exact .done hs cnt

theorem quiet (h : Stage L true c N) (safe : Safe L true c) (awake : c.status ≠ .asleep) (off : c.enabled = false) :
    Settled L c.queue c.consumed c.sent ∧ (Counts L c.sent c.consumed → c.status = .completed (output L)) := by
  cases h with
  | asleep hs _ _ _ _ => contradiction
  | pre hs _ _ start =>
    rw [LConfig.enabled,hs] at off
    cases start with
    | fork _ _ _ ins _ _ | tau ins _ => simp [Machine,Code.prog,ins] at off
  | par hs g ok _ cap =>
    have out := stopped hs g (permits safe g ok) safe.cap off
    exact ⟨out.1,fun complete => (out.2.2 complete).elim⟩
  | exit hs _ last =>
    rw [LConfig.enabled,hs] at off
    cases last with
    | empty => contradiction
    | tau ins _ => simp [Machine,Code.prog,ins] at off
  | done hs cnt => exact ⟨fun a ha => closed (cnt a ha) _ _,fun _ => hs⟩

end EulerianLE.WaveRules

namespace EulerianLE.WaveRules
open PairFrame ProbeClock BranchProgress
variable {d : ℕ} {L : Plan d} {code : Code d (Store d)} {x : ChunkIO d} {c : LConfig (Machine code x)}

structure RelaySetup (L : Plan d) (x : ChunkIO d) : Prop where
  same : L.pairs = x.2
  relay : L.relay = true
  nr : ∀ a ∈ L.pairs, L.role a ≠ .root
  ext : ∀ a ∈ L.pairs, L.role a = .outside → a = (L.outgoing a,L.incoming a)
  fresh : x.1 = .none

private theorem startRelay (setup : RelaySetup L x) :
    Start L (fun _ => 0) (fun _ => 0) (Machine (chunkCode d .relay) x).init (17 * L.pairs.length + 9) := by
  let z : Env d := ⟨Store.fresh x,fun _ => 0,fun _ => 0⟩
  let b := L.pairs.map relayBranch
  let k : Text d := exitCode L.relay
  let get : Text d := .get fun c => .par (c.store.pi.map relayBranch) k
  refine .tau (z := ⟨z,[.code (.resetCounters get)],none⟩) ?_ (.tau (z := ⟨z,[.code get],none⟩) rfl
    (.tau (z := ⟨z,[.code (.par b k)],none⟩) ?_ (.fork z _ (initial L.pairs) rfl setup.fresh ?_)))
  · unfold get k; rw [setup.relay]; rfl
  · unfold b; rw [setup.same]; rfl
  · intro q; refine ⟨rfl,setup.same.symm,by simp,?_⟩; intro n a ha
    have mem := List.mem_of_getElem? ha
    refine ⟨[.code (relayBranch a)],by simp [ha],by simp [Paid],?_⟩
    rw [setup.relay]
    by_cases out : L.role a = .outside
    · refine ⟨15,bare false,?_,by simp [Mark.Stored,bare,z,Store.fresh],by simp [bare]⟩
      rw [out]; have e := setup.ext a mem out
      exact (congrArg (fun p => Script (L.incoming a) (L.outgoing a) .outside true 15 0 0 0 0 (bare false) [.code (relayBranch p)]) e).mpr (relayOutside (L.diff a mem))
    · have nr := setup.nr a mem
      have role : L.role a = .forward ∨ L.role a = .reflector ∨ L.role a = .backward := by cases e : L.role a <;> simp_all
      exact ⟨17,bare false,relayCore (L.diff a mem) (L.sides a mem) role,by simp [Mark.Stored,bare,out],by simp [bare]⟩

theorem sleep (setup : RelaySetup L x) : Stage L false (LConfig.init (Machine (chunkCode d .relay) x)) 0 :=
  .asleep rfl (by simp [Early]) (fun _ => rfl) (fun _ _ => by simp [Paid,LConfig.init]) (startRelay setup)

structure CheckSetup (L : Plan d) (z : Env d) (j : Fin d) : Prop where
  same : z.store.pi = L.pairs
  role : L.relay = false
  init : ∀ a ∈ L.pairs, L.role a = .root ↔ a.2 = j
  other : ∀ a ∈ L.pairs, L.role a = .root ∨ L.role a = .forward ∨ L.role a = .backward
  first : (lexMin z.store.pi).map Prod.snd = some j
  order : ∀ a ∈ L.pairs, a.1 = L.incoming a ∧ a.2 = L.outgoing a
  pair : ∀ a ∈ L.pairs, z.rho a.1 = 2 ∧ z.sig a.1 = 0 ∧ z.rho a.2 = 0 ∧ z.sig a.2 = 2
  fresh : z.store.result = .none

def checkCode (j : Fin d) (a : Pair d) : Text d :=
  .orCall (if some a.2 = some j then .initiator else .participant false) a.1 a.2 (PairScript.Finish a)

private theorem checkBound (j : Fin d) (a : Pair d) : Bounded 9 [.code (checkCode j a)] := by
  unfold checkCode; split
  · intro c; apply orBound a.1 a.2 _ _ 2 _ .i3; intro o x y z; rfl
  · intro c; apply orBound a.1 a.2 _ _ 2 _ (.p3 false); intro o x y z; rfl

theorem checkCapacity (j : Fin d) (as : Pairs d) :
    Capacity ((as.map (checkCode j)).map fun b => [.code b]) (9 * as.length) := by
  induction as with
  | nil => exact .nil
  | cons a as ih => simpa [Nat.mul_add,Nat.add_comm] using Capacity.cons (checkBound j a) ih

theorem check {z : Env d} {j : Fin d} (setup : CheckSetup L z j)
    (hs : c.status = .running ⟨z,[.code (globalCheck d)],none⟩) (s : c.sent = z.sig) (r : c.consumed = z.rho) :
    Stage L true c (9 * L.pairs.length + 7) := by
  refine .pre hs ?_ (by simp [Early,setup.role]) ?_
  · intro a ha; obtain ⟨hi,hj⟩ := setup.order a ha; obtain ⟨v,w,o,g⟩ := setup.pair a ha
    rw [s,r,←hi,←hj,w,g,v,o]; simp [Paid]
  · rw [s,r]
    let b := L.pairs.map (checkCode j)
    refine .tau (z := ⟨z,[.code (.par b (exitCode L.relay))],none⟩) ?_ (.fork z _ (checkCapacity j L.pairs) rfl setup.fresh ?_)
    · have eq := setup.first; rw [setup.same] at eq
      simp only [RunState.step,bstep,globalCheck,cglB,setup.same,eq,b,checkCode,PairScript.Finish,setup.role,exitCode,checkLast]
      rfl
    · intro q; refine ⟨rfl,setup.same,by simp,?_⟩; intro n a ha
      have mem := List.mem_of_getElem? ha
      obtain ⟨hi,hj⟩ := setup.order a mem; obtain ⟨v,w,o,g⟩ := setup.pair a mem
      have ne := L.diff a mem; rw [←hi,←hj] at ne
      refine ⟨[.code (checkCode j a)],by simp [ha],?_,?_⟩
      · rw [←hi,←hj,g,v,w,o]; simp [Paid]
      · rw [←hi,←hj,g,v,w,o,setup.role]; have root := setup.init a mem
        rcases setup.other a mem with e|e|e
        · refine ⟨10,bare false,?_,by simp [Mark.Stored,bare,e],by simp [bare]⟩
          rw [e]; simp only [checkCode,Option.some.injEq,if_pos (root.mp e)]; exact initiate a.1 a.2 ne.symm
        all_goals
          have diff : a.2 ≠ j := by intro p; have := root.mpr p; rw [e] at this; contradiction
          refine ⟨9,bare false,?_,by simp [Mark.Stored,bare,e],by simp [bare]⟩
          simp only [checkCode,Option.some.injEq,if_neg diff]
          exact participant ne (Or.inl rfl) (by simp [e])

end EulerianLE.WaveRules

namespace EulerianLE.MixedZone
open WaveRules LocalHistory PairEvaluation PairFrame TrailTransfer CircleCut
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    {ρ : Run ((roundAlg G ids r).progs x) (stdTag _)} {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)} {j : Fin (G.deg ℓ)}
    {w : Walk ρ ℓ t c j} {v : G.V} {L : Plan (G.deg v)}

def label (k i : ℕ) : WaveRules.Role :=
  if i = 0 then .root else if i < k then .forward else if i = k then .reflector else .backward

theorem labels {k i} (pos : 0 < k) :
    label k i ≠ .outside ∧ (label k i = .root ↔ i = 0) ∧ (label k i = .forward ↔ 0 < i ∧ i < k) ∧
    (label k i = .reflector ↔ i = k) ∧ (label k i = .backward ↔ k < i) := by
  unfold label; split_ifs <;> simp <;> omega

structure Layout (w : Walk ρ ℓ t c j) (v : G.V) (L : Plan (G.deg v)) : Prop where
  pairs : L.pairs = rep x ℓ c v
  role : L.relay = decide (v ≠ ℓ)
  order : v = ℓ → ∀ a ∈ L.pairs, a.1 = L.incoming a ∧ a.2 = L.outgoing a
  ext : ∀ b ∈ L.pairs, L.role b = .outside → b = (L.outgoing b,L.incoming b) ∧
    ¬ Core ids r x ℓ ⟨v,L.outgoing b⟩
  index : ∀ b ∈ L.pairs, L.role b ≠ .outside → ∃ i < w.n, w.p i = ⟨v,L.outgoing b⟩ ∧ L.role b = label w.k i

theorem layout (h : Mixed ρ ℓ) (a : Ready ρ ℓ t m c) (w : Walk ρ ℓ t c j) (v : G.V) :
    ∃ L, Layout w v L := by
  classical
  let M := rep x ℓ c v
  let cw (i : Fin (G.deg v)) := PortCW ρ ℓ t ⟨v,i⟩
  let i (b : Pair (G.deg v)) := if cw b.2 then b.1 else b.2
  let o (b : Pair (G.deg v)) := if cw b.2 then b.2 else b.1
  have hp := pairing ρ h a v
  have edge (b) (hb : b ∈ M) : partner (rep x ℓ c) ⟨v,b.1⟩ = ⟨v,b.2⟩ := by
    have eq := CheckCycles.lookup (hp.nodup_iff.mpr (List.nodup_finRange _)) (p := b.1) (q := b.2) (Or.inl hb)
    simp [partner,eq]
  have classify (b : Pair (G.deg v)) : ∃ R : WaveRules.Role, b ∈ M →
      (R = .outside → b = (o b,i b) ∧ ¬ Core ids r x ℓ ⟨v,o b⟩) ∧
      (R ≠ .outside → ∃ l < w.n, w.p l = ⟨v,o b⟩ ∧ R = label w.k l) := by
    by_cases e : cw (o b)
    · obtain ⟨l,lt,eq⟩ := w.span _ e
      exact ⟨_,fun _ => ⟨fun no => ((labels (i := l) w.pos).1 no).elim,fun _ => ⟨l,lt,eq,rfl⟩⟩⟩
    refine ⟨.outside,fun hb => ⟨fun _ => ?_,by simp⟩⟩
    have ne : ¬ cw b.2 := fun y => e (by simpa [o,y] using y)
    simp only [o,i,if_neg ne,Prod.mk.eta,true_and]
    intro core; have cc := (colors ρ h a _ core).2
    have co := (partner_iff ρ h a _).mpr core
    rw [edge b hb] at cc co
    exact ne ⟨co,cc.mpr (fun f => e (by simpa [o,ne] using (show cw b.1 from ⟨core,f⟩)))⟩
  choose R rule using classify
  let L : Plan (G.deg v) := ⟨M,decide (v ≠ ℓ),i,o,R,hp,fun b _ => by unfold i o; split <;> simp,by
    intro b hb
    have ne := (TrailMate.mate (pairing ρ h a) ⟨v,b.1⟩).1
    rw [edge b hb] at ne
    unfold i o; split <;> intro eq <;> apply ne <;> simp [eq]⟩
  refine ⟨L,rfl,rfl,?_,fun b hb => (rule b hb).1,fun b hb => (rule b hb).2⟩
  intro ev b hb; subst v
  have mem : b ∈ c.store.pi := by change b ∈ rep x ℓ c ℓ at hb; simpa [rep] using hb
  have yes : cw b.2 := ⟨Or.inl rfl,(a.sent _).trans (a.circle.pair b mem).2.2.2⟩
  change b.1 = i b ∧ b.2 = o b; simp [i,o,yes]

theorem mates (e : Layout w v L) {b} (hb : b ∈ L.pairs) :
    partner (rep x ℓ c) ⟨v,L.outgoing b⟩ = ⟨v,L.incoming b⟩ := by
  have edge : CheckCycles.Edge L.pairs (L.outgoing b) (L.incoming b) := by
    rcases L.sides b hb with s|s
    · right; exact s ▸ hb
    · left; exact s ▸ hb
  have eq := CheckCycles.lookup (L.perm.nodup_iff.mpr (List.nodup_finRange _)) edge
  simp [partner,← e.pairs,eq]

theorem findPair (e : Layout w v L) (p : Fin (G.deg v)) :
    ∃ b ∈ L.pairs, p = L.incoming b ∨ p = L.outgoing b := by
  obtain ⟨b,hb,hp⟩ := List.mem_flatMap.mp (L.perm.mem_iff.mpr (List.mem_finRange p))
  refine ⟨b,hb,?_⟩; have := L.sides b hb; simp at hp; grind


theorem point (e : Layout w v L) {b} (hb : b ∈ L.pairs) :
    L.role b ≠ .outside ↔ Core ids r x ℓ ⟨v,L.outgoing b⟩ := by
  constructor
  · intro ne; obtain ⟨i,_,p,_⟩ := e.index b hb ne; rw [←p]; exact (w.cw i).1
  · exact fun co ne => (e.ext b hb ne).2 co

theorem pure (h : Mixed ρ ℓ) (a : Ready ρ ℓ t m c) (e : Layout w v L) :
    Plain L ↔ ¬ Border ids r x ℓ v := by
  constructor
  · rintro clean ⟨p,no⟩; obtain ⟨b,hb,eq⟩ := findPair e p
    have core := (point e hb).mp (clean b hb); apply no
    rcases eq with rfl|rfl
    · rw [←mates e hb]; exact (partner_iff ρ h a _).mpr core
    · exact core
  · exact fun clean b hb => (point e hb).mpr (by by_contra bad; exact clean ⟨_,bad⟩)

theorem row (h : Mixed ρ ℓ) (a : Ready ρ ℓ t m c) (e : Layout w v L) (i) (lt : i < w.n)
    (p : Fin (G.deg v)) (eq : w.p i = ⟨v,p⟩) : ∃ b ∈ L.pairs, p = L.outgoing b ∧ L.role b = label w.k i := by
  obtain ⟨b,hb,rfl|rfl⟩ := findPair e p
  · have co := (w.cw i).1; rw [eq,←mates e hb] at co
    obtain ⟨l,_,pl,_⟩ := e.index b hb ((point e hb).mpr ((partner_iff ρ h a _).mp co))
    have dir := w.cw l; rw [pl] at dir
    have cw := (w.cw i).2; rw [eq,←mates e hb] at cw
    exact ((colors ρ h a _ dir.1).2.mp cw dir.2).elim
  · obtain ⟨l,hl,pl,role⟩ := e.index b hb ((point e hb).mpr (eq ▸ (w.cw i).1))
    rw [w.unique l i hl lt (pl.trans eq.symm)] at role
    exact ⟨b,hb,rfl,role⟩

end EulerianLE.MixedZone

namespace EulerianLE.MixedZone
open WaveRules LocalHistory PairEvaluation PairFrame TrailTransfer CircleCut
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    {ρ : Run ((roundAlg G ids r).progs x) (stdTag _)} {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)} {j : Fin (G.deg ℓ)}
    {w : Walk ρ ℓ t c j} {v : G.V} {L : Plan (G.deg v)}

section Node
variable (ρ)
abbrev node (v : G.V) (u : ℕ) (obs : Fin (G.deg v) → ℕ) :
    LConfig (Machine (chunkCode _ (chunkKind r (ids v))) (x v)) := view (ρ.cfg u) v obs

theorem enabled (v : G.V) (u : ℕ) (obs) : (node ρ v u obs).enabled = (ρ.cfg u).enabled v := by
  cases hs : (ρ.cfg u).status v with
  | asleep | completed => simp [node,Config.enabled,LConfig.enabled,view,hs]
  | running s =>
    change (view (ρ.cfg u) v obs).enabled = _
    cases hi : ((roundAlg G ids r).progs x v).step s <;> simp [Config.enabled,LConfig.enabled,view,hs,hi]


end Node

theorem wire (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) (p : G.Port) (u) :
    D ρ p u ≤ S ρ (G.link p) u := Nat.le.intro (TrailWire.wire ρ p u)

def Allow (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) (u : ℕ) (R : WaveRules.Role) (i o : G.Port) :=
  D ρ i u ≤ 3 ∧ D ρ o u ≤ 1 ∧
  (2 < D ρ i u → R = .root ∨ R = .backward → 0 < S ρ i u) ∧
  (0 < D ρ o u → 2 ≤ S ρ o u ∧ (R = .forward → 2 < S ρ o u) ∧ (R = .reflector → 0 < S ρ i u))

variable (h : Mixed ρ ℓ) (a : Ready ρ ℓ t m c) (e : Layout w v L)
include h a e

theorem borderRole (b) (hb : b ∈ L.pairs) :
    (L.role b = .root ↔ (⟨v,L.outgoing b⟩ : G.Port) = ⟨ℓ,j⟩) ∧
    (L.role b = .forward → Plain L) ∧ (L.role b = .reflector → ¬ Plain L) := by
  by_cases ext : L.role b = .outside
  · have bad := (e.ext b hb ext).2
    have ne : v ≠ ℓ := fun eq => bad (Or.inl eq)
    simp [ext,ne]
  obtain ⟨i,lt,p,role⟩ := e.index b hb ext
  rw [role,←p,←w.root,pure h a e]
  have sig := labels (i := i) w.pos; have pos := w.pos; have bound := w.bound
  have ev : (w.p i).1 = v := congrArg Sigma.fst p
  rw [←ev]
  exact ⟨sig.2.1.trans ⟨fun eq => by rw [eq],w.unique _ _ lt (by omega)⟩,
    fun eq => w.before i ((sig.2.2.1.mp eq).2),fun eq bad => bad (by rw [sig.2.2.2.1.mp eq]; exact w.witness)⟩

theorem inputs (b) (hb : b ∈ L.pairs) (ne : L.role b ≠ .outside) :
    C ρ ⟨v,L.incoming b⟩ t = 2 ∧ C ρ ⟨v,L.outgoing b⟩ t = 0 := by
  obtain ⟨i,_,p,_⟩ := e.index b hb ne
  have cw := (w.cw i).2
  obtain ⟨s,_,f⟩ := painted ρ h a _ (w.cw i).1
  have core := (partner_iff ρ h a _).mpr (w.cw i).1
  have shape := (painted ρ h a _ core).1
  rw [←mates e hb,←p]; unfold Clockwise at cw; unfold Split at s shape; omega

theorem allowSafe (low : ids v < r) {u sealed}
    (early : sealed = false → u ≤ t)
    (allow : ∀ i < w.n, Allow ρ u (label w.k i) (partner (rep x ℓ c) (w.p i)) (w.p i)) (obs) :
    Safe L sealed (node ρ v u obs) := by
  have core (b) (hb : b ∈ L.pairs) (ne : L.role b ≠ .outside) :
      Allow ρ u (L.role b) ⟨v,L.incoming b⟩ ⟨v,L.outgoing b⟩ := by
    obtain ⟨i,lt,p,role⟩ := e.index b hb ne
    have ok := allow i lt; rw [p,mates e hb,←role] at ok; exact ok
  have ext (b) (hb : b ∈ L.pairs) (eq : L.role b = .outside) (p) (side : p = L.incoming b ∨ p = L.outgoing b) :
      D ρ ⟨v,p⟩ u ≤ 2 ∧ (2 ≤ D ρ ⟨v,p⟩ u → 0 < S ρ ⟨v,p⟩ u) := by
    have no := (e.ext b hb eq).2
    have nr : ¬ NonRelay G ids r v := by
      intro nr; unfold NonRelay at nr; have := h.localLeader.1
      exact no (Or.inl (show v = ℓ from h.unique (by omega)))
    apply (MixedZone.split ρ h ⟨v,p⟩ _ nr).1
    rcases side with rfl|rfl
    · rw [←mates e hb,partner_iff ρ h a]; exact no
    · exact no
  refine ⟨?_,fun b hb => (borderRole h a e b hb).2.1,fun b hb => (borderRole h a e b hb).2.2,?_,?_,?_,?_⟩
  · obtain ⟨i⟩ := port ρ h v; obtain ⟨b,hb,_⟩ := findPair e i; exact List.ne_nil_of_mem hb
  · intro b hb ne; obtain ⟨l,g,_⟩ := core b hb ne
    exact ⟨(Nat.le_add_left _ _).trans (show ((ρ.cfg u).queue _).length + _ ≤ 3 from l),
      (Nat.le_add_left _ _).trans (show ((ρ.cfg u).queue _).length + _ ≤ 1 from g)⟩
  · intro f b hb ne
    have bd (p : G.Port) (co : Core ids r x ℓ p) : D ρ p u ≤ C ρ p t :=
      (TrailWire.mono ρ p (early f)).trans ((wire ρ p t).trans_eq (painted ρ h a p co).2.1)
    have co := (point e hb).mp ne
    have l := bd _ ((partner_iff ρ h a _).mpr co); rw [mates e hb] at l
    have g := bd _ co
    obtain ⟨z,y⟩ := inputs h a e b hb ne
    change ((ρ.cfg u).queue ⟨v,L.incoming b⟩).length + ((ρ.cfg u).queue ⟨v,L.outgoing b⟩).length + C ρ ⟨v,L.incoming b⟩ u ≤ 2
    unfold D Config.delivered at l g; unfold C at *; omega
  · intro b hb pos
    let i : G.Port := ⟨v,L.incoming b⟩
    have hit : C ρ i u < D ρ i u := Nat.lt_add_of_pos_left pos
    change MayI _ (C ρ i u) (S ρ i u)
    unfold MayI; split
    next eq => obtain ⟨lim,send⟩ := ext b hb eq _ (Or.inl rfl); exact ⟨hit.trans_le lim,fun ge => send (ge.trans_lt hit)⟩
    next ne => obtain ⟨lim,_,send,_⟩ := core b hb ne; exact ⟨hit.trans_le lim,fun ge => send (ge.trans_lt hit)⟩
  · intro b hb pos
    let o : G.Port := ⟨v,L.outgoing b⟩
    have hit : C ρ o u < D ρ o u := Nat.lt_add_of_pos_left pos
    change MayJ _ (C ρ o u) _ (S ρ o u)
    unfold MayJ; split
    next eq => obtain ⟨lim,send⟩ := ext b hb eq _ (Or.inr rfl); exact ⟨hit.trans_le lim,fun ge => send (ge.trans_lt hit)⟩
    next ne => obtain ⟨_,lim,_,send⟩ := core b hb ne; exact ⟨hit.trans_le lim,send ((Nat.zero_le _).trans_lt hit)⟩

end EulerianLE.MixedZone

namespace EulerianLE.MixedZone
open WaveRules LocalHistory PairEvaluation PairFrame TrailTransfer CircleCut
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    {ρ : Run ((roundAlg G ids r).progs x) (stdTag _)} {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)} {j : Fin (G.deg ℓ)}
    {w : Walk ρ ℓ t c j} {v : G.V} {L : Plan (G.deg v)}

variable (h : Mixed ρ ℓ) (a : Ready ρ ℓ t m c) (e : Layout w v L)
include h a e

theorem preSafe (low : ids v < r) {u} (le : u ≤ t) (obs) : Safe L false (node ρ v u obs) := by
  apply allowSafe h a e low (fun _ => le)
  intro i _
  have bd (p : G.Port) (co : Core ids r x ℓ p) : D ρ p u ≤ C ρ p t :=
    (TrailWire.mono ρ p le).trans ((wire ρ p t).trans_eq (painted ρ h a p co).2.1)
  have co := (w.cw i).1
  have cw := (w.cw i).2
  have l := bd _ ((partner_iff ρ h a _).mpr co); have g := bd _ co
  obtain ⟨s,_,f⟩ := painted ρ h a _ co
  have shape := (painted ρ h a _ ((partner_iff ρ h a _).mpr co)).1
  unfold Clockwise at cw; unfold Split at s shape
  exact ⟨by omega,by omega,fun bad => by omega,fun bad => by omega⟩

private theorem relayStage (low : ids v < r) (ne : v ≠ ℓ) : ∃ obs N, Stage L false (node ρ v t obs) N := by
  have setup : RelaySetup L (x v) := by
    refine ⟨?_,by simp [e.role,ne],?_,fun b hb eq => (e.ext b hb eq).1,h.valid.2.2 v⟩
    · rw [e.pairs]; simp [rep,ne,pairsOf]
    · intro b hb root; exact ne (congrArg Sigma.fst ((borderRole h a e b hb).1.mp root))
  have kind : chunkKind r (ids v) = .relay := by
    have eq := h.localLeader.1; have diff := mt (@h.unique v ℓ) ne
    unfold chunkKind; split_ifs <;> first | rfl | omega
  have reach (u) (le : u ≤ t) : ∃ obs N, Stage L false (node ρ v u obs) N := by
    induction u with
    | zero =>
      refine ⟨0,0,?_⟩
      have init : node ρ v 0 0 = LConfig.init (Machine (chunkCode _ (chunkKind r (ids v))) (x v)) := (execution ρ h.fair v).init
      rw [init,kind]; exact sleep setup
    | succ u ih =>
      obtain ⟨obs,N,st⟩ := ih (by omega)
      obtain ⟨b,eq|op⟩ := (execution ρ h.fair v).next u obs
      · change node ρ v (u+1) b = node ρ v u obs at eq; exact ⟨b,N,by rw [eq]; exact st⟩
      · exact ⟨b,stable st (preSafe h a e low (by omega) obs) op⟩
  exact reach t le_rfl


theorem atBoundary (low : ids v < r) (pick : (lexMin c.store.pi).map Prod.snd = some j) :
    ∃ obs N, Stage L true (node ρ v t obs) N := by
  by_cases ne : v = ℓ
  · subst v
    have setup : CheckSetup L c j := by
      have same : L.pairs = c.store.pi := by rw [e.pairs]; simp [rep]
      refine ⟨same.symm,by simp [e.role],?_,?_,pick,e.order rfl,?_,a.retained.trans (h.valid.2.2 _)⟩
      · intro b hb; rw [(borderRole h a e b hb).1,(e.order rfl b hb).2]; simp
      · intro b hb
        have plain := (pure h a e).mpr (by rintro ⟨p,no⟩; exact no (Or.inl rfl))
        have nr := (borderRole h a e b hb).2.2
        have out := plain b hb
        have notRef : L.role b ≠ .reflector := fun eq => nr eq plain
        cases eq : L.role b <;> simp [eq] at out notRef ⊢
      · rw [same]; exact a.circle.pair
    exact ⟨0,_,WaveRules.check setup a.status (funext a.sent) (funext a.used)⟩
  obtain ⟨obs,N,st⟩ := relayStage h a e low ne
  have on : (ρ.cfg t).enabled ℓ = true := by rw [Config.enabled,a.status]; rfl
  have off : (node ρ v t obs).enabled = false := by
    rw [enabled]; exact Bool.eq_false_iff.mpr fun act => ne (SchedulerGate.uniqueEnabled ρ t v ℓ act on)
  exact ⟨obs,N,initialOff st (preSafe h a e low le_rfl obs) off (fun b hb co => (inputs h a e b hb co).1.ge)⟩

end EulerianLE.MixedZone

namespace EulerianLE.MixedZone
open WaveRules LocalHistory PairEvaluation PairFrame TrailTransfer CircleCut
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    {ρ : Run ((roundAlg G ids r).progs x) (stdTag _)} {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)} {j : Fin (G.deg ℓ)}
    {w : Walk ρ ℓ t c j} {v : G.V} {L : Plan (G.deg v)}
variable {P : ∀ v, Plan (G.deg v)}

structure Setup (w : Walk ρ ℓ t c j) (m : Fin (G.deg ℓ) → Fin (G.deg ℓ)) (P : ∀ v, Plan (G.deg v)) : Prop where
  hyp : Mixed ρ ℓ
  cut : Ready ρ ℓ t m c
  pick : (lexMin c.store.pi).map Prod.snd = some j
  plan : ∀ v, Layout w v (P v)

def Active (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) (P : ∀ v, Plan (G.deg v)) (u : ℕ) :=
  ∀ v, ids v < r → ∃ obs N, Stage (P v) true (node ρ v u obs) N

def prev (n i : ℕ) := if i = 0 then n-1 else i-1

def F (w : Walk ρ ℓ t c j) (u i : ℕ) := 2 < S ρ (w.p i) u
def B (w : Walk ρ ℓ t c j) (u i : ℕ) := 0 < S ρ (G.link (w.p i)) u

variable (H : Setup w m P)
include H

theorem backPort (i) : partner (rep x ℓ c) (w.p i) = G.link (w.p (prev w.n i)) := by
  have hn := w.pos.trans w.bound
  cases i with
  | zero =>
    have eq := incoming ρ H.hyp H.cut w (w.n-1)
    rw [Nat.sub_add_cancel hn,w.wrap] at eq; exact eq
  | succ i => exact incoming ρ H.hyp H.cut w i

theorem indexed {i} (lt : i < w.n) {R : WaveRules.Role → G.Port → G.Port → Prop}
    (all : ∀ v, ids v < r → ∀ b ∈ (P v).pairs, R ((P v).role b) ⟨v,(P v).incoming b⟩ ⟨v,(P v).outgoing b⟩) :
    R (label w.k i) (G.link (w.p (prev w.n i))) (w.p i) := by
  suffices aux : ∀ v p, w.p i = (⟨v,p⟩ : G.Port) → R (label w.k i) (G.link (w.p (prev w.n i))) (w.p i) from aux _ _ rfl
  intro v p eq; obtain ⟨b,hb,rfl,role⟩ := row H.hyp H.cut (H.plan v) i lt p eq
  have low := noCount ρ H.hyp (w.cw i).1; rw [eq] at low
  rw [←backPort H,eq,mates (H.plan v) hb,←role]; exact all v low b hb

theorem cause {u} (act : Active ρ P u) (i) (lt : i < w.n) :
    S ρ (G.link (w.p (prev w.n i))) u ≤ 1 ∧ S ρ (w.p i) u ≤ 3 ∧
    (B w u (prev w.n i) → if i = w.k then F w u (prev w.n i) else B w u i) ∧
    (F w u i → i ≠ 0 → if i = w.k then B w u i else F w u (prev w.n i)) := by
  have val := indexed H lt (R := fun R p q => Paid R (C ρ p u) (C ρ q u) (S ρ p u) (S ρ q u))
    (fun v low b hb => by obtain ⟨_,_,st⟩ := act v low; exact debt st b hb)
  have sig := labels (i := i) w.pos
  obtain ⟨l,g,b,f⟩ := val sig.1
  have bd (p) : C ρ p u ≤ S ρ (G.link p) u := (Nat.le_add_left _ _).trans (wire ρ p u)
  have left := bd (G.link (w.p (prev w.n i))); rw [G.link_involutive] at left
  have right := bd (w.p i)
  refine ⟨l,g,fun hit => ?_,fun hit ne => ?_⟩
  · specialize b hit; simp only [sig.2.2.2.1] at b; by_cases e : i = w.k
    · rw [if_pos e] at b ⊢; exact b.trans_le left
    · rw [if_neg e] at b ⊢; exact b.trans_le right
  · specialize f hit (mt sig.2.1.mp ne); simp only [sig.2.2.2.1] at f
    by_cases e : i = w.k
    · rw [if_pos e] at f ⊢; exact f.trans_le right
    · rw [if_neg e] at f ⊢; exact f.trans_le left

theorem order {u} (act : Active ρ P u) : FourWaves.Order w.n w.k (F w u) (B w u) := by
  have pos := w.pos; have bound := w.bound
  refine ⟨pos,bound,?_,?_,?_,?_,?_⟩
  · intro i lt ne hit
    simpa [ne,prev] using (cause H act _ lt).2.2.2 hit (by omega)
  · intro i lt ne hit
    simpa [ne] using (cause H act _ lt).2.2.1 hit
  · simpa [prev,Nat.ne_of_gt pos] using (cause H act _ bound).2.2.1
  · simpa [prev,Nat.ne_of_gt pos,Ne.symm (Nat.ne_of_gt pos)] using (cause H act 0 (by omega)).2.2.1
  · intro hit; simpa using (cause H act _ bound).2.2.2 hit (by omega)

theorem safe {u} (le : t ≤ u) (act : Active ρ P u) (v) (low : ids v < r) (obs) :
    Safe (P v) true (node ρ v u obs) := by
  apply allowSafe H.hyp H.cut (H.plan v) low (by simp)
  intro i lt; rw [backPort H]
  have pos := w.pos; have bound := w.bound
  have prevlt : prev w.n i < w.n := by unfold prev; split <;> omega
  have small : S ρ (G.link (w.p i)) u ≤ 1 := by
    by_cases e : i+1 < w.n
    · exact (cause H act _ e).1
    · have eq : prev w.n 0 = i := by simp [prev]; omega
      simpa only [eq] using (cause H act 0 (by omega)).1
  have large := (cause H act _ prevlt).2.1
  have l := wire ρ (G.link (w.p (prev w.n i))) u; rw [G.link_involutive] at l
  have g := wire ρ (w.p i) u
  have sig := labels (i := i) pos
  obtain ⟨first,second,front,last⟩ := FourWaves.first (order H act)
  refine ⟨l.trans large,g.trans small,?_,?_⟩
  · intro hit role; have f : F w u (prev w.n i) := hit.trans_le l
    rcases role with e|e
    · have := sig.2.1.mp e; subst i; exact last f
    · have := sig.2.2.2.2.mp e; exact second _ (by unfold prev; split <;> omega) prevlt f
  · intro hit; have b : B w u i := hit.trans_le g
    have eq : S ρ (w.p i) t = 2 := (w.cw i).2
    refine ⟨eq.ge.trans (QuietExit.sentMono ρ le _),fun e => first i (sig.2.2.1.mp e).2 b,?_⟩
    intro e; have := sig.2.2.2.1.mp e; subst i
    simpa [prev,Nat.ne_of_gt pos,B] using front b

end EulerianLE.MixedZone

namespace EulerianLE.MixedZone
open WaveRules LocalHistory PairEvaluation PairFrame TrailTransfer CircleCut
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    {ρ : Run ((roundAlg G ids r).progs x) (stdTag _)} {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)} {j : Fin (G.deg ℓ)}
    {w : Walk ρ ℓ t c j} {v : G.V} {L : Plan (G.deg v)}
variable {P : ∀ v, Plan (G.deg v)}
variable (H : Setup w m P)
include H

theorem active {u} (le : t ≤ u) : Active ρ P u := by
  induction u,le using Nat.le_induction with
  | base => exact fun v low => atBoundary H.hyp H.cut (H.plan v) low H.pick
  | succ u le ih =>
    intro v low; obtain ⟨obs,N,st⟩ := ih v low
    obtain ⟨b,eq|op⟩ := (execution ρ H.hyp.fair v).next u obs
    · change node ρ v (u+1) b = node ρ v u obs at eq; exact ⟨b,N,by rw [eq]; exact st⟩
    · exact ⟨b,stable st (safe H le ih v low obs) op⟩

theorem drain (v : G.V) (low : ids v < r) (u) : ∃ z, t ≤ z ∧ u ≤ z ∧
    Settled (P v) (fun i => ((ρ.cfg z).queue ⟨v,i⟩).length) (fun i => C ρ ⟨v,i⟩ z) (fun i => S ρ ⟨v,i⟩ z) ∧
    (Counts (P v) (fun i => S ρ ⟨v,i⟩ z) (fun i => C ρ ⟨v,i⟩ z) → (ρ.cfg z).status v = .completed (output (P v))) := by
  obtain ⟨a,aw⟩ := (execution ρ H.hyp.fair v).awake
  have later (k) (le : t ≤ k) : ∃ z, k ≤ z ∧ (ρ.cfg z).enabled v = false := by
    obtain ⟨obs,N,st⟩ := active H le v low
    induction N using Nat.strong_induction_on generalizing k obs with
    | h N ih =>
      cases on : (ρ.cfg k).enabled v with
      | false => exact ⟨k,le_rfl,on⟩
      | true =>
        obtain ⟨b,op⟩ := (execution ρ H.hyp.fair v).go k obs ((enabled ρ v k obs).trans on)
        obtain ⟨M,lt,next⟩ := WaveRules.step st (safe H le (active H le) v low obs) op
        obtain ⟨z,uz,off⟩ := ih M lt (k+1) (by omega) b next
        exact ⟨z,by omega,off⟩
  obtain ⟨z,le,off⟩ := later (max t (max u a)) (by omega)
  have tz : t ≤ z := by omega
  obtain ⟨obs,_,st⟩ := active H tz v low
  exact ⟨z,tz,by omega,quiet st (safe H tz (active H tz) v low obs) (aw z (by omega) obs) ((enabled ρ v z obs).trans off)⟩

theorem still (i) (lt : i < w.n) (u) :
    let p := G.link (w.p (prev w.n i))
    let q := w.p i
    ∃ z, u ≤ z ∧ Closed (label w.k i) (C ρ p z) (C ρ q z) (S ρ p z) (S ρ q z)
      ((ρ.cfg z).queue p).length ((ρ.cfg z).queue q).length := by
  have aux (v : G.V) (p : Fin (G.deg v)) (eq : w.p i = ⟨v,p⟩) :
      ∃ z, u ≤ z ∧ Settled (P v) (fun i => ((ρ.cfg z).queue ⟨v,i⟩).length) (fun i => C ρ ⟨v,i⟩ z) (fun i => S ρ ⟨v,i⟩ z) := by
    have low := noCount ρ H.hyp (w.cw i).1; rw [eq] at low
    obtain ⟨z,_,le,ok,_⟩ := drain H v low u; exact ⟨z,le,ok⟩
  dsimp only; rw [←backPort H]
  generalize ee : w.p i = q; obtain ⟨v,p⟩ := q
  obtain ⟨b,hb,rfl,role⟩ := row H.hyp H.cut (H.plan v) i lt p ee
  obtain ⟨z,le,ok⟩ := aux v _ ee
  rw [mates (H.plan v) hb,←role]; exact ⟨z,le,ok b hb⟩

def Forward (w : Walk ρ ℓ t c j) (i) := ∃ u, F w u i
def Reverse (w : Walk ρ ℓ t c j) (i) := ∃ u, B w u i

theorem flow (i) (lt : i < w.n) :
    (Forward w (prev w.n i) → if i = w.k then Reverse w (prev w.n i) else Forward w i) ∧
    (Reverse w i → if i = w.k then Forward w i else Reverse w (prev w.n i)) := by
  have sig := labels (i := i) w.pos
  constructor
  · rintro ⟨u,hit⟩
    obtain ⟨y,arr⟩ := TrailWire.arrive ρ H.hyp.fair (G.link (w.p (prev w.n i))) u
    rw [G.link_involutive] at arr
    obtain ⟨z,le,ok⟩ := still H i lt y
    have full := Nat.lt_of_lt_of_le hit (arr.trans (TrailWire.mono ρ _ le))
    split
    next eq => exact ⟨z,ok.front (sig.2.2.2.1.mpr eq) full⟩
    next ne => exact ⟨z,ok.left sig.1 (mt sig.2.2.2.1.mp ne) full⟩
  · rintro ⟨u,hit⟩
    obtain ⟨y,arr⟩ := TrailWire.arrive ρ H.hyp.fair (w.p i) u
    obtain ⟨z,le,ok⟩ := still H i lt y
    have full := Nat.lt_of_lt_of_le hit (arr.trans (TrailWire.mono ρ _ le))
    split
    next eq => exact ⟨z,ok.back (sig.2.2.2.1.mpr eq) full⟩
    next ne => exact ⟨z,ok.right sig.1 (mt sig.2.2.2.1.mp ne) full⟩

theorem complete : ∀ i < w.n, Forward w i ∧ Reverse w i := by
  have pos := w.pos; have bound := w.bound
  obtain ⟨z,_,ok⟩ := still H 0 (by omega) 0
  refine FourWaves.complete pos bound ⟨z,ok.root (by simp [label])⟩ ?_ ?_ ?_ ?_ ?_
  · intro i lt ne; simpa [prev,ne] using (flow H _ lt).1
  · intro i lt ne; simpa [prev,ne] using (flow H _ lt).2
  · simpa [prev,Nat.ne_of_gt pos] using (flow H _ bound).1
  · simpa [prev,Ne.symm (Nat.ne_of_gt pos)] using (flow H 0 (by omega)).2
  · simpa using (flow H _ bound).2

end EulerianLE.MixedZone

namespace EulerianLE.MixedZone
open WaveRules LocalHistory PairEvaluation PairFrame TrailTransfer CircleCut
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    {ρ : Run ((roundAlg G ids r).progs x) (stdTag _)} {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)} {j : Fin (G.deg ℓ)}
    {w : Walk ρ ℓ t c j} {v : G.V} {L : Plan (G.deg v)}
variable {P : ∀ v, Plan (G.deg v)}
variable (H : Setup w m P)
include H

theorem target (i) (lt : i < w.n) :
    let p := partner (rep x ℓ c) (w.p i)
    let q := w.p i
    ∃ y, ∀ u, y ≤ u → t ≤ u → S ρ p u = 1 ∧ S ρ q u = 3 ∧ 2 < D ρ p u ∧ 0 < D ρ q u := by
  have pos := w.pos; have bound := w.bound
  have prevlt : prev w.n i < w.n := by unfold prev; split <;> omega
  obtain ⟨⟨a,f⟩,⟨b,g⟩⟩ := complete H i lt
  obtain ⟨⟨c',p⟩,⟨d,q⟩⟩ := complete H _ prevlt
  obtain ⟨z,l⟩ := TrailWire.arrive ρ H.hyp.fair (G.link (w.p (prev w.n i))) c'
  rw [G.link_involutive] at l
  obtain ⟨s,r'⟩ := TrailWire.arrive ρ H.hyp.fair (w.p i) b
  dsimp only; rw [backPort H]
  refine ⟨max (max a d) (max z s),fun u le tu => ?_⟩
  obtain ⟨small,large,_⟩ := cause H (active H tu) i lt
  have x1 := Nat.lt_of_lt_of_le q (QuietExit.sentMono ρ (show d ≤ u by omega) _)
  have x3 := Nat.lt_of_lt_of_le f (QuietExit.sentMono ρ (show a ≤ u by omega) _)
  exact ⟨le_antisymm small x1,le_antisymm large x3,
    Nat.lt_of_lt_of_le p (l.trans (TrailWire.mono ρ _ (by omega))),
    Nat.lt_of_lt_of_le g (r'.trans (TrailWire.mono ρ _ (by omega)))⟩

theorem each (v : G.V) (low : ids v < r) (b) (hb : b ∈ (P v).pairs) :
    let i : G.Port := ⟨v,(P v).incoming b⟩
    let o : G.Port := ⟨v,(P v).outgoing b⟩
    ∃ z, ∀ u, z ≤ u → t ≤ u →
      Closed ((P v).role b) (C ρ i u) (C ρ o u) (S ρ i u) (S ρ o u) ((ρ.cfg u).queue i).length ((ρ.cfg u).queue o).length →
      Goal ((P v).role b) (C ρ i u) (C ρ o u) (S ρ i u) (S ρ o u) := by
  dsimp only
  by_cases ext : (P v).role b = .outside
  · have out := ((H.plan v).ext b hb ext).2
    have nr : ¬ NonRelay G ids r v := by
      intro nr; have := H.hyp.localLeader.1; unfold NonRelay at nr
      exact out (Or.inl (show v = ℓ from H.hyp.unique (by omega)))
    have left : ¬ Core ids r x ℓ ⟨v,(P v).incoming b⟩ := by
      rw [←mates (H.plan v) hb,partner_iff ρ H.hyp H.cut]; exact out
    obtain ⟨s,si⟩ := (MixedZone.split ρ H.hyp _ left nr).2
    obtain ⟨z,so⟩ := (MixedZone.split ρ H.hyp _ out nr).2
    refine ⟨max s z,fun u le _ _ => ?_⟩
    obtain ⟨ci,vi⟩ := si u (by omega)
    obtain ⟨co,vo⟩ := so u (by omega)
    simp [Goal,ext,ci,vi,co,vo]
  · obtain ⟨i,lt,eq,_⟩ := (H.plan v).index b hb ext
    obtain ⟨z,go⟩ := target H i lt
    refine ⟨z,fun u le tu quiet => ?_⟩
    have ans := go u le tu; rw [eq,mates (H.plan v) hb] at ans
    obtain ⟨si,so,di,dj⟩ := ans
    obtain ⟨ci,co⟩ := quiet.consumed ext di dj
    simp [Goal,ext,ci,co,si,so]

def result (x : ∀ v, CIO G v) (ids : G.V → ℕ) (r : ℕ) (P : ∀ v, Plan (G.deg v)) (v : G.V) : CIO G v :=
  if ids v < r then output (P v) else x v

theorem returns : ρ.Outputs (result x ids r P) := by
  intro v; unfold result
  split
  next low =>
    have all (b) : ∃ z, ∀ u, z ≤ u → t ≤ u →
        Settled (P v) (fun i => ((ρ.cfg u).queue ⟨v,i⟩).length) (fun i => C ρ ⟨v,i⟩ u) (fun i => S ρ ⟨v,i⟩ u) →
        b ∈ (P v).pairs →
        Goal ((P v).role b) (C ρ ⟨v,(P v).incoming b⟩ u) (C ρ ⟨v,(P v).outgoing b⟩ u)
          (S ρ ⟨v,(P v).incoming b⟩ u) (S ρ ⟨v,(P v).outgoing b⟩ u) := by
      by_cases hb : b ∈ (P v).pairs
      · obtain ⟨z,go⟩ := each H v low b hb
        exact ⟨z,fun u le tu off _ => go u le tu (off b hb)⟩
      · exact ⟨0,fun _ _ _ _ mem => (hb mem).elim⟩
    choose f hf using all
    obtain ⟨z,tz,le,off,done⟩ := drain H v low (Finset.univ.sup f)
    exact ⟨z,done (fun b hb => hf b z ((Finset.le_sup (f := f) (Finset.mem_univ b)).trans le) tz off hb)⟩
  next high => exact countDone ρ H.hyp v (le_of_not_gt high)

end EulerianLE.MixedZone

namespace EulerianLE.WaveParity
open CheckCycles
variable {G : Network} {M N : ∀ v, Pairs (G.deg v)}

private theorem pairs {α : Type} [DecidableEq α] (f : α → α) (inv : Function.Involutive f)
    (ne : ∀ p, f p ≠ p) (K : Finset α) (closed : ∀ p ∈ K, f p ∈ K) : Even K.card := by
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    by_cases h : K.Nonempty
    · obtain ⟨p,hp⟩ := h
      have hf : f p ∈ K.erase p := Finset.mem_erase.mpr ⟨ne _,closed p hp⟩
      have sub : (K.erase p).erase (f p) ⊂ K :=
        lt_trans (Finset.erase_ssubset hf) (Finset.erase_ssubset hp)
      have even := ih _ sub (by
        intro q hq; rw [Finset.mem_erase,Finset.mem_erase] at hq ⊢
        exact ⟨fun e => hq.2.1 (inv.injective e),fun eq => hq.1 ((inv q).symm.trans (congrArg f eq)),closed q hq.2.2⟩)
      obtain ⟨i,eq⟩ := even
      have := Finset.card_erase_add_one hp
      have := Finset.card_erase_add_one hf
      exact ⟨i+1,by omega⟩
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- The original component stays connected when a single pair is removed
from it: a cut separating the two ends would have both parities. -/
theorem reconnect (pair : ∀ v, IsPairing (M v)) (core : G.Port → Prop)
    (links : ∀ p, core p → core (G.link p)) (swap : ∀ p, core p → core (partner M p))
    (a : G.Port) (inside : core a)
    (keep : ∀ p, core p → p ≠ a → p ≠ partner M a → SameCircuit N p (partner M p)) :
    SameCircuit N a (partner M a) := by
  classical
  let K := Finset.univ.filter (fun p => core p ∧ SameCircuit N a p)
  have mem (p) : p ∈ K ↔ core p ∧ SameCircuit N a p := by simp [K]
  have self := (mem a).mpr ⟨inside,.refl _⟩
  by_contra bad
  have even := pairs G.link G.link_involutive G.link_ne K (by
    intro p hp; obtain ⟨c,path⟩ := (mem p).mp hp
    exact (mem _).mpr ⟨links p c,.trans _ _ _ path (.rel _ _ (Or.inl rfl))⟩)
  have odd := pairs (partner M) (fun p => (TrailMate.mate pair p).2) (fun p => (TrailMate.mate pair p).1) (K.erase a) (by
    intro p hp; obtain ⟨ne,rest⟩ := Finset.mem_erase.mp hp
    obtain ⟨c,path⟩ := (mem _).mp rest
    have diff : p ≠ partner M a := fun eq => bad (eq ▸ path)
    exact Finset.mem_erase.mpr ⟨fun eq => diff ((TrailMate.mate pair p).2.symm.trans (congrArg (partner M) eq)),
      (mem _).mpr ⟨swap p c,.trans _ _ _ path (keep p c ne diff)⟩⟩)
  obtain ⟨i,eq⟩ := even; obtain ⟨j,eq'⟩ := odd; have := Finset.card_erase_add_one self; omega

theorem matchPort (pair : ∀ v, IsPairing (M v)) {v : G.V} {b} (mem : b ∈ M v) :
    partner M ⟨v,b.1⟩ = ⟨v,b.2⟩ := by
  have hit := lookup ((pair v).nodup_iff.mpr (List.nodup_finRange _)) (p := b.1) (q := b.2) (Or.inl mem)
  simp [partner,hit]

theorem edge (pair : ∀ v, IsPairing (M v)) {v : G.V} {b} (mem : b ∈ M v) :
    SameCircuit M ⟨v,b.1⟩ ⟨v,b.2⟩ := .rel _ _ (Or.inr (matchPort pair mem).symm)

theorem cover (pair : ∀ v, IsPairing (M v)) (v : G.V) (p : Fin (G.deg v)) :
    ∃ b ∈ M v, p = b.1 ∨ p = b.2 := by
  obtain ⟨b,hb,hp⟩ := List.mem_flatMap.mp ((pair v).mem_iff.mpr (List.mem_finRange p))
  exact ⟨b,hb,by simpa using hp⟩

theorem lift (pair : ∀ v, IsPairing (M v)) (all : ∀ v b, b ∈ M v → SameCircuit N ⟨v,b.1⟩ ⟨v,b.2⟩)
    {p q} (old : SameCircuit M p q) : SameCircuit N p q := by
  induction old with
  | refl => exact .refl _
  | rel p q eq =>
    rcases eq with eq|rfl
    · exact .rel _ _ (Or.inl eq)
    obtain ⟨v,p⟩ := p; obtain ⟨b,hb,rfl|rfl⟩ := cover pair v p
    · rw [matchPort pair hb]; exact all v b hb
    · have eq := (TrailMate.mate pair ⟨v,b.1⟩).2; rw [matchPort pair hb] at eq
      rw [eq]; exact .symm _ _ (all v b hb)
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ l r => exact .trans _ _ _ l r

end EulerianLE.WaveParity

namespace EulerianLE.WaveParity
variable {G : Network} {M N : ∀ v, Pairs (G.deg v)}

theorem spliceLift (pair : ∀ v, IsPairing (M v)) (core : G.Port → Prop)
    (links : ∀ p, core p → core (G.link p)) (swap : ∀ p, core p → core (partner M p))
    (v : G.V) (a b : Fin (G.deg v) × Fin (G.deg v)) (ha : a ∈ M v) (hb : b ∈ M v)
    (inside : core ⟨v,a.1⟩) (outside : ¬ core ⟨v,b.1⟩)
    (diff : ∀ u, u ≠ v → N u = M u) (here : N v = splice (M v) a b) :
    (∀ u, IsPairing (N u)) ∧ SameCircuit N ⟨v,a.1⟩ ⟨v,b.1⟩ ∧
    ∀ p q, SameCircuit M p q → SameCircuit N p q := by
  have pair' (u) : IsPairing (N u) := by
    by_cases e : u = v
    · subst u; rw [here]; exact CheckOrient.splicePairing (pair v) ha hb (by rintro rfl; contradiction)
    · rw [diff _ e]; exact pair u
  have fst : SameCircuit N ⟨v,a.1⟩ ⟨v,b.2⟩ := edge pair' (b := (a.1,b.2)) (by simp [here,splice])
  have snd : SameCircuit N ⟨v,b.1⟩ ⟨v,a.2⟩ := edge pair' (b := (b.1,a.2)) (by simp [here,splice])
  have kept (d) (hd : d ∈ M v) (na : d ≠ a) (nb : d ≠ b) : d ∈ N v := by
    rw [here,splice]
    exact List.mem_append_left _ ((List.mem_erase_of_ne nb).mpr ((List.mem_erase_of_ne na).mpr hd))
  have back : SameCircuit N ⟨v,a.1⟩ ⟨v,a.2⟩ := by
    rw [←matchPort pair ha]
    apply reconnect pair core links swap _ inside
    rintro ⟨u,p⟩ co left right
    rw [matchPort pair ha] at right
    obtain ⟨d,hd,hp⟩ := cover pair u p
    have mem : d ∈ N u := by
      by_cases eq : u = v
      · subst u; apply kept d hd
        · rintro rfl; rcases hp with rfl|rfl <;> contradiction
        · rintro rfl; apply outside; rcases hp with rfl|rfl
          · exact co
          · have e := (TrailMate.mate pair ⟨v,d.1⟩).2; rw [matchPort pair hd] at e
            exact e ▸ swap _ co
      · rw [diff _ eq]; exact hd
    rcases hp with rfl|rfl
    · rw [matchPort pair hd]; exact edge pair' mem
    · have e := (TrailMate.mate pair ⟨u,d.1⟩).2; rw [matchPort pair hd] at e
      rw [e]; exact .symm _ _ (edge pair' mem)
  have meet : SameCircuit N ⟨v,a.1⟩ ⟨v,b.1⟩ := .trans _ _ _ back (.symm _ _ snd)
  refine ⟨pair',meet,fun _ _ => lift pair ?_⟩
  intro u d hd; by_cases e : u = v
  · subst u
    by_cases na : d = a
    · subst d; exact back
    by_cases nb : d = b
    · subst d; exact .trans _ _ _ (.symm _ _ meet) fst
    exact edge pair' (kept d hd na nb)
  · exact edge pair' (by rw [diff _ e]; exact hd)

end EulerianLE.WaveParity

namespace EulerianLE.MixedZone
open WaveRules LocalHistory PairEvaluation PairFrame TrailTransfer CircleCut
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    {ρ : Run ((roundAlg G ids r).progs x) (stdTag _)} {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)} {j : Fin (G.deg ℓ)}
    {w : Walk ρ ℓ t c j} {v : G.V} {L : Plan (G.deg v)}
variable {P : ∀ v, Plan (G.deg v)}
variable (H : Setup w m P)
include H

theorem firstSide (v) (b) (hb : b ∈ (P v).pairs) :
    (P v).role b ≠ .outside ↔ Core ids r x ℓ ⟨v,b.1⟩ := by
  rw [point (H.plan v) hb]
  have sides := (P v).sides b hb
  rcases sides with e|e
  · have eq : b.1 = (P v).incoming b := congrArg Prod.fst e
    rw [eq,←mates (H.plan v) hb,partner_iff ρ H.hyp H.cut]
  · have eq : b.1 = (P v).outgoing b := congrArg Prod.fst e
    rw [eq]

theorem elsewhere (v : G.V) (ne : v ≠ (w.p w.k).1) :
    pairsOf G (result x ids r P) v = rep x ℓ c v := by
  have same := (H.plan v).pairs
  by_cases low : ids v < r
  · have no : (P v).pairs.find? (fun b => ((P v).role b).bit) = none := by
      apply List.find?_eq_none.mpr; intro b hb
      have diff : (P v).role b ≠ .reflector := by
        intro eq
        obtain ⟨i,_,p,role⟩ := (H.plan v).index b hb (by simp [eq])
        have := (labels w.pos).2.2.2.1.mp (role.symm.trans eq)
        subst i; exact ne (congrArg Sigma.fst p.symm)
      cases e : (P v).role b <;> simp [e,WaveRules.Role.bit] at diff ⊢
    simp [pairsOf,result,low,output,spliceAt,no,←same]
  · have diff : v ≠ ℓ := by rintro rfl; have := H.hyp.localLeader.1; omega
    simp [pairsOf,result,low,rep,diff]

omit H in
private theorem selected {α : Type} {xs : List α} {test : α → Bool} (ok : ∃ b ∈ xs, test b = true) :
    ∃ b ∈ xs, test b = true ∧ xs.find? test = some b := by
  cases e : xs.find? test with
  | some b => exact ⟨b,List.mem_of_find?_eq_some e,List.find?_some e,rfl⟩
  | none => obtain ⟨a,ha,hit⟩ := ok; exact (List.find?_eq_none.mp e a ha hit).elim

theorem here (v : G.V) (p : Fin (G.deg v)) (eq : w.p w.k = ⟨v,p⟩) :
    ∃ a ∈ rep x ℓ c v, ∃ b ∈ rep x ℓ c v,
      Core ids r x ℓ ⟨v,a.1⟩ ∧ ¬ Core ids r x ℓ ⟨v,b.1⟩ ∧
      pairsOf G (result x ids r P) v = splice (rep x ℓ c v) a b := by
  have low := noCount ρ H.hyp (w.cw w.k).1; rw [eq] at low
  have border := w.witness; rw [eq] at border
  have ne : v ≠ ℓ := by intro same; obtain ⟨i,bad⟩ := border; exact bad (Or.inl same)
  have ext : ¬ Plain (P v) := fun pl => (pure H.hyp H.cut (H.plan v)).mp pl border
  unfold Plain at ext; push Not at ext
  obtain ⟨a,ma,bit,wit⟩ := selected (xs := (P v).pairs) (test := fun a => ((P v).role a).bit) (by
    obtain ⟨z,hz,_,e⟩ := row H.hyp H.cut (H.plan v) _ w.bound p eq
    exact ⟨z,hz,by rw [e,(labels w.pos).2.2.2.1.mpr rfl]; rfl⟩)
  obtain ⟨b,mb,cls,sel⟩ := selected (xs := (P v).pairs) (test := fun b => decide (((P v).role b).cls = .counting)) (by
    obtain ⟨z,hz,e⟩ := ext; exact ⟨z,hz,by simp [e,WaveRules.Role.cls]⟩)
  have same := (H.plan v).pairs
  rw [←same]
  refine ⟨a,ma,b,mb,(firstSide H v a ma).mp ?_,mt (firstSide H v b mb).mpr ?_,?_⟩
  · intro out; rw [out] at bit; contradiction
  · cases e : (P v).role b <;> simp [e,WaveRules.Role.cls] at cls ⊢
  · change (result x ids r P v).2 = _
    have lt : ids v < r := low
    simp [result,lt,output,(H.plan v).role,ne,spliceAt,wit,sel]

end EulerianLE.MixedZone

namespace EulerianLE.MixedZone
open WaveRules LocalHistory PairEvaluation PairFrame TrailTransfer CircleCut
variable {G : Network} {ids : G.V → ℕ} {r : ℕ} {x : ∀ v, CIO G v}
    {ρ : Run ((roundAlg G ids r).progs x) (stdTag _)} {ℓ : G.V}
    {t : ℕ} {m : Fin (G.deg ℓ) → Fin (G.deg ℓ)} {c : Env (G.deg ℓ)} {j : Fin (G.deg ℓ)}
    {w : Walk ρ ℓ t c j} {v : G.V} {L : Plan (G.deg v)}
variable {P : ∀ v, Plan (G.deg v)}
variable (H : Setup w m P)
include H

theorem valid : ValidConfig G ids (r+1) (result x ids r P) := by
  let v := (w.p w.k).1
  let N := pairsOf G (result x ids r P)
  obtain ⟨a,ha,b,hb,inside,outside,eq⟩ := here H v (w.p w.k).2 rfl
  obtain ⟨pair,meet,keep⟩ := WaveParity.spliceLift (N := N) (pairing ρ H.hyp H.cut)
    (Core ids r x ℓ) (fun _ => cross ρ H.hyp) (fun p => (partner_iff ρ H.hyp H.cut p).mpr)
    v a b ha hb inside outside (elsewhere H) eq
  refine ⟨pair,?_,?_⟩
  · intro p
    by_cases co : Core ids r x ℓ p
    · obtain ⟨q,old,high⟩ := escape ρ H.hyp H.cut outside
      have reach := keep _ _ (connect ρ H.hyp H.cut co inside)
      exact ⟨q,.trans _ _ _ reach (.trans _ _ _ meet (keep _ _ old)),Nat.succ_le_succ high⟩
    · obtain ⟨q,old,high⟩ := escape ρ H.hyp H.cut co
      exact ⟨q,keep _ _ old,Nat.succ_le_succ high⟩
  · intro u; unfold result; split; rfl; exact H.hyp.valid.2.2 u

end EulerianLE.MixedZone

namespace EulerianLE.MixedZone

theorem finish (G : Network) (hG : G.IsEulerian) (ids : G.V → ℕ) (hid : Function.Injective ids)
    (r : ℕ) (hr : 1 ≤ r) (x : ∀ u, CIO G u) (hx : ValidConfig G ids r x)
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) (hρ : IsFair ρ)
    (ℓ : G.V) (hℓ : IsLocalLeader ids r (pairsOf G x) ℓ) (hc : ∃ u, r ≤ ids u) :
    ∃ y, ρ.Outputs y ∧ ValidConfig G ids (r + 1) y := by
  have h : Mixed ρ ℓ := ⟨hG,hid,hr,hx,hρ,hℓ,hc⟩
  obtain ⟨t,m,c,a⟩ := cutExists ρ h
  obtain ⟨j,cw,pick⟩ := launch ρ h a
  obtain ⟨w⟩ := walk ρ h a cw
  choose P plan using layout h a w
  have H : Setup w m P := ⟨h,a,pick,plan⟩
  exact ⟨_,returns H,valid H⟩

end EulerianLE.MixedZone

open EulerianLE

theorem solution (G : Network) (hG : G.IsEulerian) (ids : G.V → ℕ) (hid : Function.Injective ids)
    (r : ℕ) (hr : 1 ≤ r) (x : ∀ u, CIO G u) (hx : ValidConfig G ids r x)
    (ρ : Run ((roundAlg G ids r).progs x) (stdTag _)) (hρ : IsFair ρ)
    (ℓ : G.V) (hℓ : IsLocalLeader ids r (pairsOf G x) ℓ) (hc : ∃ u, r ≤ ids u) :
    ∃ y, ρ.Outputs y ∧ ValidConfig G ids (r + 1) y := MixedZone.finish G hG ids hid r hr x hx ρ hρ ℓ hℓ hc
