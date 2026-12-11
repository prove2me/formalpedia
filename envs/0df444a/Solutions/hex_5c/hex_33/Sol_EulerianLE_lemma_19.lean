-- Prove2me | solution 1 for EulerianLE.lemma_19
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-11T21:01:10.463466+00:00
-- url     : https://prove2.me/submissions/ea90d13c-e0d2-45c8-8192-fbc9d9795cf1

import Definitions.hex_35.hex_5e.Def_EulerianLE_Code
import Mathlib
import Definitions.hex_01.hex_35.Def_EulerianLE_LReach
import Definitions.hex_a6.hex_1b.Def_EulerianLE_chunkCode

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

namespace EulerianLE
variable {deg : ℕ} {Out : Type} {P : NodeProg deg Out}

private theorem firedPort {q : Fin deg → ℕ} {gs : List (Guard deg)} {k n g i}
    (h : fireFrom q gs k = some (n,g,i)) : g ∈ gs ∧ i ∈ g.ports := by
  induction gs generalizing k with
  | nil => simp [fireFrom] at h
  | cons a gs ih =>
    cases e : a.select q with
    | none => simp [fireFrom,e] at h; exact ⟨List.mem_cons_of_mem _ (ih h).1,(ih h).2⟩
    | some j => simp [fireFrom,e] at h; obtain ⟨rfl,rfl,rfl⟩ := h
                have hh := List.find?_some e; simp at hh; exact ⟨by simp,hh.1⟩

theorem localOpCount {c z : LConfig P} (op : c.opStep = some z) (i : Fin deg) :
    z.sent i + z.consumed i = c.sent i + c.consumed i ∨
    (z.sent i + z.consumed i = c.sent i + c.consumed i + 1 ∧ c.Touches i) := by
  cases hs : c.status with
  | asleep | completed => simp [LConfig.opStep,hs] at op
  | running s =>
    cases hi : P.step s with
    | send j k =>
      simp [LConfig.opStep,hs,hi] at op; subst z; by_cases e : i=j <;> simp [e,Function.update,LConfig.Touches,hs,hi,Instr.Touches] <;> omega
    | tau k | complete k => simp [LConfig.opStep,hs,hi] at op; subst z; exact Or.inl rfl
    | test gs fl sc =>
      cases hf : fireFrom c.queue gs 0 with
      | none => cases fl <;> simp [LConfig.opStep,hs,hi,hf] at op; subst z; exact Or.inl rfl
      | some tuple =>
        obtain ⟨n,g,j⟩ := tuple; cases hg : g.take <;> simp [LConfig.opStep,hs,hi,hf,hg] at op <;> subst z
        · exact Or.inl rfl
        · by_cases e : i=j
          · subst i; refine Or.inr ⟨by simp [Function.update,Nat.add_assoc],?_⟩; simp only [LConfig.Touches,hs,hi,Instr.Touches]; exact ⟨g,(firedPort hf).1,(firedPort hf).2⟩
          · left; simp [Function.update,e]

/-- The local termination criterion forbids overshooting the port budget. -/
theorem localPortCap {d : ℕ} (h : LocalCond2 P d) {c : LConfig P} (hr : LReach P c) (i : Fin deg) : c.sent i + c.consumed i ≤ d := by
  induction hr with
  | refl => simp [LConfig.init]
  | @tail c z reach step ih =>
    cases step with
    | wake | deliver => exact ih
    | op z op =>
      rcases localOpCount op i with eq|⟨inc,touch⟩
      · omega
      · have ne : c.sent i + c.consumed i ≠ d := fun eq => ((h c reach i).2 eq) c .refl z op touch
        omega

private theorem sentMono {c z : LConfig P} (op : c.opStep = some z) (i : Fin deg) : c.sent i ≤ z.sent i := by
  unfold LConfig.opStep at op; repeat' split at op
  all_goals first | contradiction | (injection op with eq; subst z; dsimp; first | exact le_rfl | (simp only [Function.update_apply]; split <;> simp_all))

/-- Even pulses only observed, not yet consumed, fit into the same budget as prior sends. -/
theorem localObservedCap {d : ℕ} (h : LocalCond2 P d) (drain : LocalCond3 P) {c : LConfig P} (hr : LReach P c) (i : Fin deg) : c.sent i + c.obs i ≤ d := by
  obtain ⟨z,ops,hobs⟩ := drain c hr i
  have aux : LReach P z ∧ c.sent i ≤ z.sent i := by
    clear hobs
    induction ops with
    | refl => exact ⟨hr,le_rfl⟩
    | tail _ op ih => exact ⟨ih.1.tail (.op _ _ op),ih.2.trans (sentMono op i)⟩
  exact (Nat.add_le_add aux.2 hobs).trans (localPortCap h aux.1 i)

end EulerianLE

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

section Local
variable {deg : Nat} {O : Type} {Q : NodeProg deg O} {a b : LConfig Q} {o : O}

private theorem donePersists (hs : a.status = .completed o)
    (step : LStep Q a b) : b.status = .completed o := by
  cases step with
  | wake h => rw [hs] at h; contradiction
  | deliver => exact hs
  | op _ h => simp [LConfig.opStep, hs] at h

/-- At the handoff the local port budget is spent, even though arbitrary
further arrivals to this completed node are still legal local steps. -/
theorem spentOnExit {d : Nat} (cond : LocalCond2 Q d) (reach : LReach Q a)
    (hs : a.status = .completed o) (i : Fin deg) : a.sent i + a.consumed i = d := by
  apply (cond a reach i).mp
  intro b path z op
  have hd : b.status = .completed o := by
    clear op
    induction path with
    | refl => exact hs
    | tail _ step ih => exact donePersists ih step
  simp [LConfig.opStep, hd] at op

end Local
end PulseAccounting
end EulerianLE

namespace EulerianLE.CountingChunk
open ChunkParallel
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

private theorem invariant {x : ChunkIO d} {c : LConfig (Prog x)} (h : LReach _ c) : Shape x c := by
  induction h with
  | refl => exact Shape.asleep _ rfl (fun _ => ⟨rfl,rfl,rfl⟩)
  | tail _ step ih => exact stable ih step

/-- A stronger version of the counting case of Lemma 19(1): at return each
individual port, not just their sum, has sent and consumed exactly twice. -/
theorem completed {x : ChunkIO d} {c : LConfig (chunkProg d .counting x)} (reach : LReach _ c)
    (done : c.status.isDone = true) (i : Fin d) : c.sent i = 2 ∧ c.consumed i = 2 := by
  cases invariant reach with
  | completed _ _ ct => exact ⟨(ct i).1,(ct i).2.1⟩
  | _ => simp_all [Status.isDone]

theorem localCond1 (x : ChunkIO d) : LocalCond1 (chunkProg d .counting x) := by
  intro c h hd; exact Finset.sum_congr rfl fun i _ => (completed h hd i).1.trans (completed h hd i).2.symm

private theorem touchPar {x : ChunkIO d} {c : LConfig (Prog x)} {ctx bs ls}
    (hs : c.status = .running ⟨ctx,[.code .done],some bs⟩) (tr : Tracks bs ls) (ct : Counters c ls)
    {p} (touch : c.Touches p) : c.sent p + c.consumed p < 4 := by
  let st : (Prog x).State := ⟨ctx,[.code .done],some bs⟩
  change c.status = .running st at hs
  have instr : Dispatch ctx [.code .done] bs (fun v => (v.store.result,v.store.pi)) ((Prog x).step st) := dispatch ..
  simp only [LConfig.Touches,hs] at touch
  generalize hi : (Prog x).step st = ins at instr touch
  cases instr with
  | tau | halt | join => contradiction
  | send j i c' s hp =>
    change i = p at touch; subst p
    obtain ⟨b,_,hh⟩ := picked tr hp; obtain ⟨rfl,_,_,_⟩ := sendLine _ _ _ hh
    rw [(ct i).1,(ct i).2.1]; cases hl : ls i <;> first | decide | simp [hl,bstep,stk,takeN,BStep.sendAt] at hh
  | test gs sc guards _ =>
    obtain ⟨g,hm,mem⟩ := touch; obtain ⟨j,f,hp⟩ := guards g hm
    obtain ⟨i,_,hh⟩ := picked tr hp
    obtain ⟨ports,_,_⟩ := testLine _ _ _ hh
    have eq : p = i := by simpa [ports] using mem
    subst p; rw [(ct i).1,(ct i).2.1]; cases hl : ls i <;> first | decide | simp [hl,bstep,stk,takeN,BStep.sendAt] at hh

private theorem touchLt {x : ChunkIO d} {c : LConfig (Prog x)} (hr : LReach _ c) {p}
    (h : c.Touches p) : c.sent p + c.consumed p < 4 := by
  cases invariant hr with
  | par _ _ _ hs tr ct => exact touchPar hs tr ct h
  | asleep hs _ | completed _ hs _ => simp [LConfig.Touches,hs] at h
  | start hs _ | spawn _ hs _ | reset _ hs _ | join _ hs _ | finish _ hs _ =>
    rw [LConfig.Touches,hs] at h; exact h.elim

/-- Once the four operations at a Counting port are spent, even a successful
test belonging to another parallel branch cannot inspect that port. -/
theorem spentTerminated {x : ChunkIO d} {c : LConfig (Prog x)} (hr : LReach _ c) (i : Fin d)
    (spent : c.sent i + c.consumed i = 4) : PortTerminated _ c i := by
  intro a path z op touch
  have hl : 4 ≤ a.sent i + a.consumed i := by
    clear touch op z
    induction path with
    | refl => omega
    | tail _ step ih =>
      cases step with
      | wake | deliver => exact ih
      | op _ op => rcases localOpCount op i with eq|⟨eq,_⟩ <;> omega
  exact (Nat.not_lt_of_ge hl) (touchLt (hr.trans path) touch)

private theorem liveAt {x : ChunkIO d} {c : LConfig (Prog x)} {ctx bs ls}
    (hs : c.status = .running ⟨ctx,[.code .done],some bs⟩) (tr : Tracks bs ls)
    (i : Fin d) (live : ls i ≠ .exit) (avail : 0 < c.queue i) : ∃ z, c.opStep = some z := by
  let st : (Prog x).State := ⟨ctx,[.code .done],some bs⟩
  change c.status = .running st at hs
  have instr : Dispatch ctx [.code .done] bs (fun v => (v.store.result,v.store.pi)) ((Prog x).step st) := dispatch ..
  simp only [LConfig.opStep,hs]; generalize hi : (Prog x).step st = ins at instr ⊢
  cases instr with
  | join | send | tau | halt => exact ⟨_,rfl⟩
  | test gs sc _ _ =>
    have hp : Pick ctx bs i.val (bstep ctx (stk i (ls i))) := ⟨_,tr.pos i,rfl⟩
    have hnf : bstep ctx (stk i (ls i)) ≠ .finished := by cases hl : ls i <;> simp_all [stk,bstep,takeN,BStep.sendAt]
    obtain ⟨g,f,h,hg⟩ := testCovers (ctx := ctx) (bs := bs) (main := [.code .done]) (out := fun v => (v.store.result,v.store.pi)) hi hp hnf
    obtain ⟨ports,need,_⟩ := testLine _ _ _ h
    have ok := readyGuard g hg c.queue i (by simp [ports]) (by rw [need]; omega) 0
    cases hf : fireFrom c.queue gs 0 with
    | none => contradiction
    | some v => obtain ⟨n,g,p⟩ := v; cases ht : g.take <;> simp [hf,ht]

private theorem disabled {x : ChunkIO d} {c : LConfig (Prog x)} (h : c.opStep = none) : c.enabled = false := by
  unfold LConfig.opStep at h; unfold LConfig.enabled; repeat' split at h
  all_goals simp_all

private theorem obsLedger {O : Type} {P : NodeProg d O} {c : LConfig P} (hr : LReach P c) (p : Fin d) :
    c.obs p ≤ c.consumed p + c.queue p := by
  induction hr with
  | refl => exact le_rfl
  | @tail c z _ st ih =>
    cases st with
    | wake => exact ih
    | deliver q _ => dsimp only; by_cases he : p = q <;> simp_all [Function.update] <;> omega
    | op z op =>
      unfold LConfig.opStep at op; repeat' split at op
      all_goals first | contradiction | (cases op; exact ih) | skip
      all_goals cases op; dsimp only
      all_goals rename_i i hf _
      all_goals have len := PulseAccounting.firedLength hf
      all_goals by_cases he : p = i <;> simp_all [Function.update] <;> omega

private def Allowed {x : ChunkIO d} (feed : Bool) (a b : LConfig (Prog x)) :=
  a.opStep = some b ∨ feed = true ∧ LStep _ a b
private abbrev Walk {x : ChunkIO d} (feed : Bool) := Relation.ReflTransGen (Allowed (x := x) feed)
private def Goal {x : ChunkIO d} (feed : Bool) (target : ℕ) (i : Fin d) (c : LConfig (Prog x)) : Prop :=
  if feed then c.sent i + c.consumed i = 4 else target ≤ c.consumed i

private theorem obsMono {U : Type} {P : NodeProg d U} {c z : LConfig P} (op : c.opStep = some z) (i : Fin d) :
    c.obs i ≤ z.obs i := by
  unfold LConfig.opStep at op; repeat' split at op
  all_goals first | contradiction | (cases op; exact le_rfl) | (cases op; dsimp only; simp [Function.update]; split <;> simp_all)

private theorem parGoal {x : ChunkIO d} (feed : Bool) (target : ℕ) (small : target ≤ 2) (i : Fin d)
    {c : LConfig (Prog x)} {ctx bs ls} (hs : c.status = .running ⟨ctx,[.code .done],some bs⟩)
    (tr : Tracks bs ls) (ct : Counters c ls) (hr : LReach _ c) (bound : feed = false → target ≤ c.obs i) :
    ∃ z, Walk feed c z ∧ Goal feed target i z := by
  classical
  by_cases stop : Goal feed target i c
  · exact ⟨c,.refl,stop⟩
  have live : ls i ≠ .exit := by
    intro h; have hc := ct i; cases feed <;> simp_all [Goal,ns,nc,no]
  obtain ⟨a,z,path,op,hs',ct',hr',bd'⟩ : ∃ (a z : LConfig (Prog x)), Walk feed c a ∧ a.opStep = some z ∧
      a.status = c.status ∧ Counters a ls ∧ LReach _ a ∧ (feed = false → target ≤ a.obs i) := by
    cases he : c.opStep with
    | some z => exact ⟨c,z,.refl,he,rfl,ct,hr,bound⟩
    | none =>
      have mustFeed : feed = true := by
        cases feed with
        | true => rfl
        | false =>
          have ledger := obsLedger hr i; have bd := bound rfl
          have neg : ¬ target ≤ c.consumed i := stop
          obtain ⟨z,h⟩ := liveAt hs tr i live (by omega)
          rw [he] at h; contradiction
      let a : LConfig (Prog x) := {c with queue := Function.update c.queue i (c.queue i+1)}
      have st : LStep _ c a := .deliver _ i (disabled he)
      have avail : 0 < a.queue i := by simp [a]
      obtain ⟨z,hz⟩ := liveAt (c := a) hs tr i live avail
      exact ⟨a,z,.single (Or.inr ⟨mustFeed,st⟩),hz,rfl,ct,hr.tail st,bound⟩
  have path' : Walk feed c z := path.tail (Or.inl op)
  cases parStep (hs'.trans hs) tr ct' op with
  | joined ctx hy ctZ =>
    refine ⟨z,path',?_⟩
    have hc := ctZ i; cases feed <;> simp_all [Goal,ns,nc]
  | parallel ctx' bs' ls' hz trZ lt ctZ =>
    obtain ⟨y,rest,good⟩ := parGoal feed target small i hz trZ ctZ (hr'.tail (.op _ _ op))
      (fun h => (bd' h).trans (obsMono op i))
    exact ⟨y,path'.trans rest,good⟩
termination_by remaining ls

private theorem drainedOfWalk {x : ChunkIO d} {c z : LConfig (Prog x)} (h : Walk false c z) :
    Relation.ReflTransGen (fun a b : LConfig (Prog x) => a.opStep = some b) c z := by
  induction h with
  | refl => exact .refl
  | tail _ mv ih => exact ih.tail (by simpa [Allowed] using mv)

theorem localCond3 (x : ChunkIO d) : LocalCond3 (chunkProg d .counting x) := by
  intro c hr i
  cases invariant hr with
  | par ctx bs ls hs tr ct =>
    have h := (ct i).2.2
    have b : c.obs i ≤ 2 := by rw [h]; cases ls i <;> decide
    obtain ⟨z,path,ok⟩ := parGoal false (c.obs i) b i hs tr ct hr (fun _ => le_rfl)
    exact ⟨z,drainedOfWalk path,ok⟩
  | _ => refine ⟨c,.refl,?_⟩; rename_i ct; have h := ct i; simp_all [ns,no,nc]

private def CanSpend {x : ChunkIO d} (i : Fin d) (c : LConfig (Prog x)) :=
  ∃ z, Relation.ReflTransGen (LStep _) c z ∧ z.sent i + z.consumed i = 4

private theorem realWalk {x : ChunkIO d} {c z : LConfig (Prog x)} (h : Walk true c z) : Relation.ReflTransGen (LStep _) c z := by
  induction h with
  | refl => exact .refl
  | tail _ mv ih => exact ih.tail (mv.elim (LStep.op _ _) (·.2))

private theorem viaOp {x : ChunkIO d} {i : Fin d} {c z : LConfig (Prog x)} (h : c.opStep = some z)
    (rest : CanSpend i z) : CanSpend i c := by
  obtain ⟨y,path,done⟩ := rest; exact ⟨y,path.head (.op _ _ h),done⟩

private theorem canSpawn {x : ChunkIO d} {c : LConfig (Prog x)} {ctx}
    (hs : c.status = .running ⟨ctx,[.code (fork d)],none⟩) (ct : Counters c (fun _ => .send₀))
    (hr : LReach _ c) (i : Fin d) : CanSpend i c := by
  let bs := ((List.finRange d).map fun i => Code.send i (.recv i 1 (.send i (.recv i 1 .done)))).map (fun b => [Frame.code (S := Store d) b])
  let z : LConfig (Prog x) := {c with status := .running ⟨ctx,[.code .done],some bs⟩}
  have op : c.opStep = some z := by rw [LConfig.opStep,hs]; rfl
  apply viaOp op
  obtain ⟨y,path,done⟩ := parGoal (c := z) true 0 (by decide) i rfl initialTracks ct (hr.tail (.op _ _ op)) (by simp)
  refine ⟨y,?_,done⟩
  exact realWalk path

private theorem canReset {x : ChunkIO d} {c : LConfig (Prog x)} {ctx}
    (hs : c.status = .running ⟨ctx,[.code (.resetCounters (fork d))],none⟩) (ct : Counters c (fun _ => .send₀))
    (hr : LReach _ c) (i : Fin d) : CanSpend i c := by
  let z : LConfig (Prog x) := {c with status := .running ⟨{ctx with sig := fun _ => 0, rho := fun _ => 0},[.code (fork d)],none⟩}
  have op : c.opStep = some z := by rw [LConfig.opStep,hs]; rfl
  exact viaOp op (canSpawn (c := z) rfl ct (hr.tail (.op _ _ op)) i)

private theorem canStart {x : ChunkIO d} {c : LConfig (Prog x)} (hs : c.status = .running (Prog x).init)
    (ct : Counters c (fun _ => .send₀)) (hr : LReach _ c) (i : Fin d) : CanSpend i c := by
  let z : LConfig (Prog x) := {c with status := .running ⟨⟨Store.fresh x,fun _ => 0,fun _ => 0⟩,[.code (.resetCounters (fork d))],none⟩}
  have op : c.opStep = some z := by rw [LConfig.opStep,hs]; rfl
  exact viaOp op (canReset (c := z) rfl ct (hr.tail (.op _ _ op)) i)

private theorem canSpend {x : ChunkIO d} {c : LConfig (Prog x)} (hr : LReach _ c) (i : Fin d) : CanSpend i c := by
  cases invariant hr with
  | par ctx bs ls hs tr ct =>
    obtain ⟨y,path,done⟩ := parGoal true 0 (by decide) i hs tr ct hr (by simp)
    exact ⟨y,realWalk path,done⟩
  | spawn _ hs ct => exact canSpawn hs ct hr i
  | reset _ hs ct => exact canReset hs ct hr i
  | start hs ct => exact canStart hs ct hr i
  | asleep hs ct =>
    have h := LStep.wake c hs
    obtain ⟨z,path,done⟩ := canStart (c := {c with status := .running (Prog x).init}) rfl ct (hr.tail h) i
    exact ⟨z,path.head h,done⟩
  | _ => refine ⟨c,.refl,?_⟩; rename_i ct; have h := ct i; simp_all [ns,nc]

theorem localCond2 (x : ChunkIO d) : LocalCond2 (chunkProg d .counting x) 4 := by
  intro c hr i; refine ⟨?_,spentTerminated hr i⟩; intro term
  obtain ⟨z,path,done⟩ := canSpend hr i
  suffices z.sent i + z.consumed i = c.sent i + c.consumed i by omega
  clear done; induction path with
  | refl => rfl
  | tail before st ih =>
    cases st with
    | wake | deliver => exact ih
    | op z op => rcases localOpCount op i with eq|⟨_,touch⟩; exact eq.trans ih; exact (term _ before _ op touch).elim

/-- The entire Counting case of Lemma 19, for arbitrary local pulse deliveries.
No pairing or graph hypothesis is necessary for this program. -/
theorem conditions (x : ChunkIO d) : LocalCond1 (chunkProg d .counting x) ∧ LocalCond2 (chunkProg d .counting x) 4 ∧
    LocalCond3 (chunkProg d .counting x) := ⟨localCond1 x,localCond2 x,localCond3 x⟩

end EulerianLE.CountingChunk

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

private theorem leftIn {M : Pairs d} {p q} (edge : Edge M p q) : p ∈ ends M := by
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
private theorem reconnect {M W : Pairs d} {vs : List (Fin d)} (s : Support M W vs)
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

private theorem liftConnected {M N W : Pairs d} (edges : ∀ a ∈ M, Connected N W a.1 a.2) {p q} (con : Connected M W p q) : Connected N W p q := by
  induction con with
  | refl => exact .refl _
  | arc e => exact .arc e
  | matchEdge e => rcases e with e|e; exact edges _ e; exact (edges _ e).symm
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij

private theorem choose {M W : Pairs d} {vs} (nd : (ends M).Nodup) (mem : vs ∈ gammaCycles M W) : ∃ a ∈ M,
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

private theorem feedOnce {c : PC code s₀ out} {ctx main bs N} (cap : Capacity bs N)
    (hs : c.status = .running ⟨ctx,main,some bs⟩) (off : c.opStep = none) : ∃ a z,
    LStep _ c a ∧ a.status = c.status ∧ a.opStep = some z := by
  let st : (code.prog s₀ out).State := ⟨ctx,main,some bs⟩
  change c.status = .running st at hs
  have ins : Dispatch ctx main bs out ((code.prog s₀ out).step st) := dispatch ..
  simp only [LConfig.opStep,hs] at off; generalize hi : (code.prog s₀ out).step st = instr at ins off
  cases ins with
  | join | tau | send | halt => contradiction
  | test gs sc _ _ =>
    obtain ⟨g,mem,j,f,pick⟩ := waiting ctx main bs out hi
    obtain ⟨need,p,hp⟩ := guardInfo cap pick
    have miss : fireFrom c.queue gs 0 = none := by
      cases h : fireFrom c.queue gs 0 with
      | none => rfl
      | some v => obtain ⟨n,g',p'⟩ := v; cases ht : g'.take <;> simp [h,ht] at off
    have quiet : c.enabled = false := by simp [LConfig.enabled,hs,hi,miss]; rfl
    let a : PC code s₀ out := {c with queue := Function.update c.queue p (c.queue p + 1)}
    suffices h : ∃ z, a.opStep = some z by obtain ⟨z,hz⟩ := h; exact ⟨a,z,LStep.deliver _ p quiet,rfl,hz⟩
    have h := readyGuard g mem a.queue p hp (by dsimp [a]; simp only [Function.update_self]; omega) 0
    change c.status = .running st at hs; have ha : a.status = .running st := hs
    simp only [LConfig.opStep,ha,hi]; cases hf : fireFrom a.queue gs 0 with
    | none => contradiction
    | some v => obtain ⟨n,g',p'⟩ := v; cases ht : g'.take <;> simp [hf,ht]

/-- From any bounded collection of parallel branches a legal continuation
reaches the join. Deliver at most one pulse between two operations, and only
when the node is disabled. This asserts existence, not scheduler fairness. -/
theorem canJoin {c : PC code s₀ out} {ctx main bs N} (cap : Capacity bs N)
    (hs : c.status = .running ⟨ctx,main,some bs⟩) : ∃ a ctx',
    Relation.ReflTransGen (LStep _) c a ∧ a.status = .running ⟨ctx',main,none⟩ := by
  obtain ⟨a,z,path,hst,op⟩ : ∃ a z, Relation.ReflTransGen (LStep _) c a ∧ a.status = c.status ∧ a.opStep = some z := by
    cases h : c.opStep with
    | some z => exact ⟨c,z,.refl,rfl,h⟩
    | none => obtain ⟨a,z,st,hst,op⟩ := feedOnce cap hs h; exact ⟨a,z,.single st,hst,op⟩
  have toZ := path.tail (LStep.op _ _ op)
  rcases advance cap (hst.trans hs) op with done|⟨m,lt,ctx',bs',running,cap'⟩
  · exact ⟨z,ctx,toZ,done⟩
  · obtain ⟨final,w,rest,endSt⟩ := canJoin cap' running
    exact ⟨final,w,toZ.trans rest,endSt⟩
termination_by N

end EulerianLE.BranchProgress

namespace EulerianLE.ObservationDrain
variable {d : ℕ} {O : Type} {P : NodeProg d O}

def Payable (c : LConfig P) (i : Fin d) (n : ℕ) := ∃ z,
  Relation.ReflTransGen (fun a b : LConfig P => a.opStep = some b) c z ∧ n ≤ z.consumed i

private theorem consumedMono {c z : LConfig P} (op : c.opStep = some z) (i : Fin d) : c.consumed i ≤ z.consumed i := by
  unfold LConfig.opStep at op; repeat' split at op
  all_goals first | contradiction | (cases op; exact le_rfl) | (cases op; dsimp only; simp [Function.update]; split <;> simp_all)

private theorem disabled {c : LConfig P} (off : c.enabled = false) : c.opStep = none := by
  unfold LConfig.enabled at off; unfold LConfig.opStep; repeat' split at *
  all_goals simp_all

private theorem already {c : LConfig P} {i n} (h : Payable c i n) (off : c.opStep = none) : n ≤ c.consumed i := by
  obtain ⟨z,path,hn⟩ := h; rcases path.cases_head with rfl|⟨_,op,_⟩; exact hn; rw [off] at op; contradiction

private theorem persists {c z : LConfig P} {i n} (h : Payable c i n) (op : c.opStep = some z) : Payable z i n := by
  obtain ⟨y,path,hn⟩ := h; rcases path.cases_head with rfl|⟨w,op',tail⟩
  · exact ⟨_,.refl,hn.trans (consumedMono op i)⟩
  · rw [op] at op'; cases op'; exact ⟨y,tail,hn⟩

/-- It suffices to discharge a debt at the instruction that first creates it.
A deterministic operation cannot invalidate a previous operations-only witness;
a legal external event can occur only once any previous debt is paid. -/
theorem ofNew (check : ∀ (c z : LConfig P), LReach P c → c.opStep = some z → ∀ i,
    c.obs i < z.obs i → Payable z i (z.obs i)) : LocalCond3 P := by
  intro c hr i; change Payable c i (c.obs i); induction hr with
  | refl => exact ⟨_,.refl,le_rfl⟩
  | @tail c z path st ih => cases st with
    | wake hs => have paid := already ih (by simp [LConfig.opStep,hs]); exact ⟨_,.refl,paid⟩
    | deliver j off => have paid := already ih (disabled off); exact ⟨_,.refl,paid⟩
    | op y op =>
      by_cases h : c.obs i < z.obs i
      · exact check _ z path op i h
      · obtain ⟨y,walk,paid⟩ := persists ih op; exact ⟨y,walk,by omega⟩

private theorem findShrink {α : Type} {a b : α → Bool} {p : α} (xs : List α)
    (ha : xs.find? a = some p) (smaller : ∀ x, b x = true → a x = true) (keep : b p = true) : xs.find? b = some p := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    cases hx : a x with
    | false => have no : b x = false := by cases hb : b x <;> simp_all
               simpa [List.find?,no] using ih (by simpa [List.find?,hx] using ha)
    | true => simp [List.find?,hx] at ha; subst x; simp [List.find?,keep]

theorem selectShrink {g : Guard d} {q r : Fin d → ℕ} {p} (selected : g.select q = some p)
    (shrink : ∀ i, r i ≤ q i) (keep : r p = q p) : g.select r = some p := by
  apply findShrink _ selected
  · intro x h; simp at h ⊢; exact ⟨h.1,h.2.1.trans (shrink x),h.2.2.trans (shrink x)⟩
  · have h := List.find?_some selected; simpa [keep] using h

variable {S : Type}
open BranchProgress ChunkParallel

/-- This branch has committed to the observed pulse. Other branches may
shrink any queues except the observed one before the branch runs again. -/
def Claim (Q : Fin d → ℕ) (p : Fin d) : ℕ → Stack d S → Prop
  | 0, _ => False
  | n+1, s => ∀ (ctx : Ctx d S) (r : Fin d → ℕ), (∀ i, r i ≤ Q i) → r p = Q p →
    match bstep ctx s with
    | .tau _ st => Claim r p n st
    | .block g f => g.select r = some p ∧ (g.take = true ∨ Claim r p n (f p).2)
    | _ => False

private theorem weaken {Q r : Fin d → ℕ} {p n} {s : Stack d S} (cl : Claim Q p n s)
    (le : ∀ i, r i ≤ Q i) (eq : r p = Q p) : Claim r p n s := by
  cases n with | zero => exact cl | succ n => exact fun ctx t h e => cl ctx t (fun i => (h i).trans (le i)) (e.trans eq)

def Pending (bs : List (Stack d S)) (Q : Fin d → ℕ) (p : Fin d) := ∃ j : ℕ, ∃ s n, bs[j]? = some s ∧ Claim Q p n s

private theorem updatePending {bs : List (Stack d S)} {Q r : Fin d → ℕ} {p j s t} (pend : Pending bs Q p) (sel : bs[j]? = some s)
    (le : ∀ i, r i ≤ Q i) (eq : r p = Q p) (same : ∀ n, Claim Q p n s → ∃ m, Claim r p m t) : Pending (bs.set j t) r p := by
  obtain ⟨k,u,n,hk,cl⟩ := pend; by_cases he : k=j
  · subst k; rw [sel] at hk; cases hk; obtain ⟨m,ok⟩ := same n cl
    exact ⟨j,t,m,by simp [List.getElem?_set, List.getElem?_eq_some_iff.mp sel |>.choose],ok⟩
  · exact ⟨k,u,n,by simpa [List.getElem?_set,he,Ne.symm he] using hk,weaken cl le eq⟩

theorem selected {Q : Fin d → ℕ} {gs : List (Guard d)} {k n g p} (hf : fireFrom Q gs k = some (n,g,p)) : g.select Q = some p := by
  induction gs generalizing k with
  | nil => contradiction
  | cons a gs ih => cases h : a.select Q with
    | none => exact ih (by simpa [fireFrom,h] using hf)
    | some x => simp [fireFrom,h] at hf; obtain ⟨rfl,rfl,rfl⟩ := hf; exact h

private theorem notFinished {s : Stack d S} {Q p n} (cl : Claim Q p n s) (ctx : Ctx d S) : bstep ctx s ≠ .finished := by
  intro e; cases n with | zero => exact cl | succ n => have v := cl ctx Q (fun _ => le_rfl) rfl; rw [e] at v; exact v

private theorem stepExists {code : Code d S} {s₀ : S} {out : Ctx d S → O} {c : LConfig (code.prog s₀ out)} {ctx main bs p}
    (pend : Pending bs c.queue p) (hs : c.status = .running ⟨ctx,main,some bs⟩) : ∃ z, c.opStep = some z := by
  obtain ⟨j,s,n,sel,cl⟩ := pend
  let st : (code.prog s₀ out).State := ⟨ctx,main,some bs⟩; change c.status = .running st at hs
  have ins : Dispatch ctx main bs out ((code.prog s₀ out).step st) := dispatch ..
  simp only [LConfig.opStep,hs]; generalize hi : (code.prog s₀ out).step st = instr at ins ⊢
  cases ins with
  | join | halt | tau | send => exact ⟨_,rfl⟩
  | test gs sc _ _ =>
    obtain ⟨g,f,e,hg⟩ := testCovers hi (show Pick ctx bs j (bstep ctx s) from ⟨s,sel,rfl⟩) (notFinished cl ctx)
    cases n with
    | zero => exact False.elim cl
    | succ n =>
      have v := cl ctx c.queue (fun _ => le_rfl) rfl; rw [e] at v
      have ok := List.find?_some v.1; simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      have fire := readyGuard g hg c.queue p ok.1 ok.2 0
      cases hf : fireFrom c.queue gs 0 with
      | none => contradiction
      | some triple => obtain ⟨_,g',q⟩ := triple; cases ht : g'.take <;> simp [hf,ht]

variable {N : ℕ}

private theorem pendingStep {code : Code d S} {s₀ : S} {out : Ctx d S → O} {c z : LConfig (code.prog s₀ out)} {ctx main bs p}
    (cap : Capacity bs N) (pend : Pending bs c.queue p) (hs : c.status = .running ⟨ctx,main,some bs⟩) (op : c.opStep = some z) :
    c.consumed p < z.consumed p ∨ ∃ M < N, ∃ ctx' bs', z.status = .running ⟨ctx',main,some bs'⟩ ∧ Capacity bs' M ∧ Pending bs' z.queue p := by
  have adv := BranchProgress.advance cap hs op
  have lift {w b} (h : z.status = .running ⟨w,main,some b⟩) (pending : Pending b z.queue p) :
      ∃ M < N, ∃ ctx' bs', z.status = .running ⟨ctx',main,some bs'⟩ ∧ Capacity bs' M ∧ Pending bs' z.queue p := by
    rcases adv with join|⟨m,lt,u,v,e,cm⟩
    · rw [h] at join; cases join
    · rw [h] at e; cases e; exact ⟨m,lt,_,_,h,cm,pending⟩
  let st : (code.prog s₀ out).State := ⟨ctx,main,some bs⟩; change c.status = .running st at hs
  have ins : Dispatch ctx main bs out ((code.prog s₀ out).step st) := dispatch ..
  simp only [LConfig.opStep,hs] at op; generalize hi : (code.prog s₀ out).step st = instr at ins op
  cases ins with
  | join empty => obtain ⟨j,s,n,hj,cl⟩ := pend; have he := empty s (List.mem_of_getElem? hj); subst s; exact (notFinished cl ctx rfl).elim
  | halt _ _ => cases Option.some.inj op; rcases adv with h|⟨_,_,_,_,h,_⟩ <;> cases h
  | tau j w t pick =>
    cases Option.some.inj op; apply Or.inr; apply lift rfl; obtain ⟨s,sel,h⟩ := pick
    apply updatePending pend sel (fun _ => le_rfl) rfl; intro n cl
    cases n with | zero => exact False.elim cl | succ n => have v := cl ctx _ (fun _ => le_rfl) rfl; rw [h] at v; exact ⟨_,v⟩
  | send j i w t pick =>
    cases Option.some.inj op; apply Or.inr; apply lift rfl; obtain ⟨s,sel,h⟩ := pick
    apply updatePending pend sel (fun _ => le_rfl) rfl; intro n cl
    cases n with | zero => exact False.elim cl | succ n => have v := cl ctx _ (fun _ => le_rfl) rfl; rw [h] at v; exact False.elim v
  | test gs sc _ win =>
    cases hf : fireFrom c.queue gs 0 with
    | none => simp [hf] at op
    | some triple =>
      obtain ⟨n,g,q⟩ := triple; obtain ⟨_,j,f,⟨s,sel,h⟩,succSt⟩ := win _ _ _ _ hf
      have chose := selected hf
      cases ht : g.take with
      | false =>
        simp [hf,ht,succSt] at op; subst z; apply Or.inr; apply lift rfl
        apply updatePending pend sel (fun _ => le_rfl) rfl; intro n cl
        cases n with
        | zero => exact False.elim cl
        | succ n => have v := cl ctx _ (fun _ => le_rfl) rfl; rw [h] at v; have eq := chose.symm.trans v.1; cases eq; exact ⟨_,v.2.resolve_left (by simp [ht])⟩
      | true =>
        simp [hf,ht,succSt] at op; subst z; by_cases eq : p=q
        · subst q; left; simp
        · apply Or.inr; apply lift rfl; apply updatePending pend sel
          · intro i; dsimp only; by_cases he : i=q <;> simp [Function.update,he]
          · simp [Function.update,eq]
          · intro n cl; cases n with
            | zero => exact False.elim cl
            | succ n => have v := cl ctx _ (fun _ => le_rfl) rfl; rw [h] at v; exact (eq (Option.some.inj (v.1.symm.trans chose))).elim

/-- A committed branch pays its observer before any new delivery is needed.
Other branches may win tests and take steps first; the whole parallel rank,
not just the committed branch's rank, strictly decreases. -/
theorem payPending {N : ℕ} {code : Code d S} {s₀ : S} {out : Ctx d S → O} {c : LConfig (code.prog s₀ out)} {ctx main bs p}
    (cap : Capacity bs N) (pend : Pending bs c.queue p) (hs : c.status = .running ⟨ctx,main,some bs⟩) : Payable c p (c.consumed p+1) := by
  obtain ⟨z,op⟩ := stepExists pend hs
  rcases pendingStep cap pend hs op with paid|⟨m,lt,w,b,h,cm,pending⟩
  · exact ⟨z,.single op,paid⟩
  · obtain ⟨y,tail,done⟩ := payPending cm pending h
    have := consumedMono op p; exact ⟨y,tail.head op,by omega⟩
termination_by N

end EulerianLE.ObservationDrain

namespace EulerianLE.CheckReceive
open ObservationDrain
variable {d : ℕ} {S O : Type} {code : Code d S} {s₀ : S} {out : Ctx d S → O}
private abbrev LC (code : Code d S) (s₀ : S) (out : Ctx d S → O) := LConfig (code.prog s₀ out)
private abbrev Walk {P : NodeProg d O} := Relation.ReflTransGen (fun a b : LConfig P => a.opStep = some b)

theorem selectSelf (i : Fin d) (need : ℕ) (take : Bool) (Q : Fin d → ℕ) (pos : max need 1 ≤ Q i) :
    (Guard.mk need {i} take).select Q = some i := by
  unfold Guard.select
  cases h : (List.finRange d).find? (fun q => decide (q ∈ ({i} : Finset _)) && decide (max need 1 ≤ Q q)) with
  | none => have no := List.find?_eq_none.mp h i (List.mem_finRange i); simp [pos] at no
  | some q => have ok := List.find?_some h; simp at ok; rw [ok.1]

/-- The actual path of `takeN` in the main interpreter, with no deliveries or
assumptions on the other queues. Exposes both protocol and VM counters. -/
theorem takeRun (p : Fin d) (n : ℕ) {k : Code d S} {rest ctx} {c : LC code s₀ out}
    (hs : c.status = .running ⟨ctx,.code (takeN p n k)::rest,none⟩) (ready : n ≤ c.queue p) :
    ∃ z w, Walk c z ∧ z.status = .running ⟨w,.code k::rest,none⟩ ∧ w.store = ctx.store ∧ w.sig = ctx.sig ∧
      z.sent = c.sent ∧ (∀ i, w.rho i = ctx.rho i + if i=p then n else 0) ∧
      (∀ i, z.consumed i = c.consumed i + if i=p then n else 0) ∧ (∀ i, z.queue i = c.queue i - if i=p then n else 0) := by
  induction n generalizing ctx c with
  | zero => exact ⟨c,ctx,.refl,hs,rfl,rfl,rfl,by simp,by simp,by simp⟩
  | succ n ih =>
    let w := {ctx with rho := Function.update ctx.rho p (ctx.rho p+1)}
    let a : LC code s₀ out := {c with
      status := .running ⟨w,.code (takeN p n k)::rest,none⟩
      obs := Function.update c.obs p (max (c.obs p) (c.consumed p+1)),
      queue := Function.update c.queue p (c.queue p-1), consumed := Function.update c.consumed p (c.consumed p+1)}
    have op : c.opStep = some a := by
      rw [LConfig.opStep,hs]
      have sel := selectSelf p 1 true c.queue (by omega)
      simp [Code.prog,RunState.step,takeN,bstep,fireFrom,sel,a,w]; rfl
    have left : n ≤ a.queue p := by dsimp [a]; simp; omega
    obtain ⟨z,v,path,st,store,sig,sent,rho,cons,que⟩ := ih (c := a) (ctx := w) rfl left
    refine ⟨z,v,path.head op,st,store,sig,sent,?_,?_,?_⟩
    all_goals intro i; first | rw [rho] | rw [cons] | rw [que]
    all_goals by_cases eq : i=p <;> simp [a,w,eq,Function.update] <;> omega

/-- In particular, a freshly observed `recv n` debt can be paid from the
queue already present. The non-consuming readiness test is an actual step. -/
theorem recvPays (p : Fin d) (n : ℕ) {k : Code d S} {rest ctx} {c : LC code s₀ out}
    (hs : c.status = .running ⟨ctx,.code (.recv p n k)::rest,none⟩) (ready : n ≤ c.queue p) : Payable c p (c.consumed p+n) := by
  cases n with
  | zero => exact ⟨c,.refl,le_rfl⟩
  | succ n =>
    let a : LC code s₀ out := {c with
      status := .running ⟨ctx,.code (takeN p (n+1) k)::rest,none⟩
      obs := Function.update c.obs p (max (c.obs p) (c.consumed p+(n+1)))}
    have op : c.opStep = some a := by
      rw [LConfig.opStep,hs]; have sel := selectSelf p (n+1) false c.queue (by omega)
      simp [Code.prog,RunState.step,bstep,fireFrom,sel,a]; rfl
    obtain ⟨z,_,path,_,_,_,_,_,cons,_⟩ := takeRun p (n+1) (c := a) (ctx := ctx) (k := k) (rest := rest) rfl ready
    refine ⟨z,path.head op,?_⟩; rw [cons]; simp [a]

end EulerianLE.CheckReceive

namespace EulerianLE.LocalCertificate
open ObservationDrain
variable {d : ℕ} {O : Type} {P : NodeProg d O}
abbrev Counts (d : ℕ) := Fin d → ℕ
def inc (f : Counts d) (p : Fin d) := Function.update f p (f p+1)
def nextCount (g : Guard d) (f : Counts d) (p : Fin d) := if g.take then inc f p else f
def nextQueue (g : Guard d) (Q : Counts d) (p : Fin d) := if g.take then Function.update Q p (Q p-1) else Q

def Receipt (P : NodeProg d O) (s : P.State) (Q : Counts d) (g : Guard d) (p : Fin d) :=
  ∀ z : LConfig P, z.status = .running s → z.queue = nextQueue g Q p →
    Payable z p (z.consumed p + (max g.need 1 - if g.take then 1 else 0))

/-- A proof tree over the instructions, not over deliveries. Its children
cover every actual test result for every possible queue. A live guard gives
one finite delivery pattern which can advance the instruction. -/
inductive Tree (P : NodeProg d O) (K : ℕ) : P.State → Counts d → Counts d → Prop where
  | done {s σ ρ o} (step : P.step s = .complete o) (bal : ∑ i, σ i = ∑ i, ρ i) (full : ∀ i, σ i + ρ i = K) : Tree P K s σ ρ
  | tau {s σ ρ t} (step : P.step s = .tau t) (next : Tree P K t σ ρ) : Tree P K s σ ρ
  | send {s σ ρ i t} (step : P.step s = .send i t) (openPort : σ i + ρ i < K) (next : Tree P K t (inc σ i) ρ) : Tree P K s σ ρ
  | test {s σ ρ gs sc} (step : P.step s = .test gs none sc) (live : ∃ g ∈ gs, g.ports.Nonempty)
      (openPort : ∀ g ∈ gs, ∀ i ∈ g.ports, σ i + ρ i < K)
      (next : ∀ Q n g p, fireFrom Q gs 0 = some (n,g,p) → Tree P K (sc n p) σ (nextCount g ρ p))
      (pay : ∀ Q n g p, fireFrom Q gs 0 = some (n,g,p) → Receipt P (sc n p) Q g p) : Tree P K s σ ρ

private inductive Inv (P : NodeProg d O) (K : ℕ) (c : LConfig P) : Prop where
  | asleep : c.status = .asleep → (∀ p, c.sent p = 0 ∧ c.consumed p = 0) → Inv P K c
  | run {s} : c.status = .running s → Tree P K s c.sent c.consumed → Inv P K c
  | done {o} : c.status = .completed o → (∑ i, c.sent i = ∑ i, c.consumed i) → (∀ p, c.sent p+c.consumed p=K) → Inv P K c

private theorem stable {K c z} (start : Tree P K P.init (fun _ => 0) (fun _ => 0)) (inv : Inv P K c) (st : LStep P c z) : Inv P K z := by
  cases st with
  | wake e => cases inv with
    | asleep hs zero => apply Inv.run rfl; have a : c.sent = fun _ => 0 := funext fun p => (zero p).1; have b : c.consumed = fun _ => 0 := funext fun p => (zero p).2; change Tree _ _ _ c.sent c.consumed; rwa [a,b]
    | _ => simp_all
  | deliver i off => cases inv with
    | asleep h zero => exact .asleep h zero
    | run h t => exact .run h t
    | done h a b => exact .done h a b
  | op _ op => cases inv with
    | asleep hs _ | done hs _ _ => simp [LConfig.opStep,hs] at op
    | run hs tree => cases tree with
      | done e bal full => simp [LConfig.opStep,hs,e] at op; subst z; exact .done rfl bal full
      | tau e next => simp [LConfig.opStep,hs,e] at op; subst z; exact .run rfl next
      | send e _ next => simp [LConfig.opStep,hs,e] at op; subst z; exact .run rfl next
      | @test _ _ _ gs sc e _ _ next _ =>
        cases hf : fireFrom c.queue gs 0 with
        | none => simp [LConfig.opStep,hs,e,hf] at op
        | some v => obtain ⟨n,g,p⟩ := v; have t := next _ _ _ _ hf; cases ht : g.take <;> simp [LConfig.opStep,hs,e,hf,ht] at op <;> subst z <;> apply Inv.run rfl <;> simpa [nextCount,ht,inc] using t

private theorem invariant {K c} (start : Tree P K P.init (fun _ => 0) (fun _ => 0)) (hr : LReach P c) : Inv P K c := by
  induction hr with | refl => exact .asleep rfl (fun _ => ⟨rfl,rfl⟩) | tail _ st ih => exact stable start ih st

private theorem less {c : LConfig P} {p m n} (h : Payable c p n) (le : m ≤ n) : Payable c p m := by
  obtain ⟨z,walk,ok⟩ := h; exact ⟨z,walk,le.trans ok⟩

private theorem paid {K c z} (inv : Inv P K c) (op : c.opStep = some z) (i) (fresh : c.obs i < z.obs i) : Payable z i (z.obs i) := by
  cases inv with
  | asleep hs _ | done hs _ _ => simp [LConfig.opStep,hs] at op
  | run hs tree => cases tree with
    | done e _ _ | send e _ _ | tau e _ => simp [LConfig.opStep,hs,e] at op; subst z; exact (Nat.lt_irrefl _ fresh).elim
    | @test _ _ _ gs sc e _ _ _ pay =>
      cases hf : fireFrom c.queue gs 0 with
      | none => simp [LConfig.opStep,hs,e,hf] at op
      | some triple =>
        obtain ⟨n,g,p⟩ := triple; have recv := pay _ _ _ _ hf
        cases ht : g.take <;> simp [LConfig.opStep,hs,e,hf,ht] at op <;> subst z
        all_goals by_cases he : i=p
        all_goals try (simp [Function.update,he] at fresh; done)
        all_goals subst i; dsimp only at fresh ⊢; simp only [Function.update_self] at fresh ⊢
        all_goals apply less (recv _ rfl (by simp [nextQueue,ht]))
        all_goals simp [ht,Function.update]; omega

private theorem feed {s : P.State} {gs sc} (e : P.step s = .test gs none sc) {g : Guard d} (mem : g ∈ gs) {p} (port : p ∈ g.ports)
    (c : LConfig P) (hs : c.status = .running s) : ∃ z, Relation.ReflTransGen (LStep P) c z ∧ z.status = c.status ∧
      z.sent = c.sent ∧ z.consumed = c.consumed ∧ ∃ n g' q, fireFrom z.queue gs 0 = some (n,g',q) := by
  cases hf : fireFrom c.queue gs 0 with
  | some v => obtain ⟨n,g',q⟩ := v; exact ⟨c,.refl,rfl,rfl,rfl,_,_,_,hf⟩
  | none =>
    have lt : c.queue p < max g.need 1 := by by_contra! no; exact ChunkParallel.readyGuard g mem c.queue p port no 0 hf
    let a : LConfig P := {c with queue := inc c.queue p}
    have quiet : c.enabled = false := by simp [LConfig.enabled,hs,e,hf]
    have q : a.queue p = c.queue p+1 := by simp [a,inc]
    obtain ⟨z,walk,status,sent,cons,fire⟩ := feed e mem port a (show a.status = .running s from hs)
    exact ⟨z,walk.head (.deliver _ _ quiet),status,sent,cons,fire⟩
termination_by max g.need 1 - c.queue p
decreasing_by simp [inc]; omega

private def Finish (c : LConfig P) := ∃ z, Relation.ReflTransGen (LStep P) c z ∧ z.status.isDone = true
private theorem treeFinish {K s σ ρ} (tree : Tree P K s σ ρ) : ∀ c : LConfig P, c.status = .running s → c.sent = σ → c.consumed = ρ → Finish c := by
  induction tree with
  | @done _ _ _ o e _ _ =>
    intro c hs _ _; refine ⟨{c with status := .completed o},.single (.op _ _ ?_),rfl⟩; simp [LConfig.opStep,hs,e]
  | tau e _ ih =>
    intro c hs a b; obtain ⟨z,path,ok⟩ := ih {c with status := .running _} rfl a b
    exact ⟨z,path.head (.op _ _ (by simp [LConfig.opStep,hs,e])),ok⟩
  | @send _ _ _ i t e _ _ ih =>
    intro c hs a b; obtain ⟨z,path,ok⟩ := ih {c with status := .running t,sent := inc c.sent i} rfl (by simp [a]) b
    exact ⟨z,path.head (.op _ _ (by simp [LConfig.opStep,hs,e,inc])),ok⟩
  | @test s σ ρ gs sc e live _ _ _ ih =>
    intro c hs a b; obtain ⟨g,mem,p,port⟩ := live
    obtain ⟨y,path,status,sent,cons,n,g',q,fire⟩ := feed e mem port c hs
    let z : LConfig P := {y with
      status := .running (sc n q)
      queue := nextQueue g' y.queue q
      consumed := nextCount g' y.consumed q
      obs := Function.update y.obs q (max (y.obs q) (y.consumed q + max g'.need 1))}
    have op : y.opStep = some z := by cases ht : g'.take <;> simp [LConfig.opStep,status,hs,e,fire,ht,z,nextQueue,nextCount,inc]
    obtain ⟨w,tail,ok⟩ := ih _ _ _ _ fire z rfl (sent.trans a) (by simp [z,cons,b]); exact ⟨w,(path.tail (.op _ _ op)).trans tail,ok⟩

private theorem touchLt {c : LConfig P} {K} (inv : Inv P K c) (p) (touch : c.Touches p) : c.sent p + c.consumed p < K := by
  cases inv with
  | asleep h _ | done h _ _ => simp [LConfig.Touches,h] at touch
  | run hs tree => cases tree with
    | done e _ _ | tau e _ => simp [LConfig.Touches,hs,e,Instr.Touches] at touch
    | send e lt _ => simp only [LConfig.Touches,hs,e,Instr.Touches] at touch; subst p; exact lt
    | test e _ ports _ _ => simp only [LConfig.Touches,hs,e,Instr.Touches] at touch; obtain ⟨_,mem,port⟩ := touch; exact ports _ mem p port

theorem conditions {K : ℕ} (start : Tree P K P.init (fun _ => 0) (fun _ => 0)) : LocalCond1 P ∧ LocalCond2 P K ∧ LocalCond3 P := by
  have final {c : LConfig P} (hr : LReach P c) (hd : c.status.isDone = true) :
      (∑ p, c.sent p = ∑ p, c.consumed p) ∧ (∀ p, c.sent p+c.consumed p=K) := by
    cases invariant start hr with
    | done _ bal full => exact ⟨bal,full⟩
    | _ => simp_all [Status.isDone]
  refine ⟨fun _ hr hd => (final hr hd).1,?_,ObservationDrain.ofNew (fun _ _ hr => paid (invariant start hr))⟩
  intro c hr p; constructor
  · intro ht; have finish : Finish c := by
      cases invariant start hr with
      | done h _ _ => exact ⟨_,.refl,by simp [h,Status.isDone]⟩
      | run h tree => exact treeFinish tree _ h rfl rfl
      | asleep h zero => obtain ⟨z,path,ok⟩ := treeFinish start {c with status := .running P.init} rfl (funext fun p => (zero p).1) (funext fun p => (zero p).2); exact ⟨z,path.head (.wake _ h),ok⟩
    obtain ⟨z,path,ok⟩ := finish; have full := (final (hr.trans path) ok).2 p
    suffices z.sent p+z.consumed p = c.sent p+c.consumed p by omega
    clear ok full; induction path with
    | refl => rfl
    | tail path st ih => cases st with
      | wake | deliver => exact ih
      | op _ op => rcases localOpCount op p with eq|⟨_,touch⟩; exact eq.trans ih; exact (ht _ path _ op touch).elim
  · intro full z path y op touch; have openPort := touchLt (invariant start (hr.trans path)) p touch
    suffices c.sent p+c.consumed p ≤ z.sent p+z.consumed p by omega
    clear op touch openPort; induction path with
    | refl => rfl
    | tail _ st ih => cases st with
      | wake | deliver => exact ih
      | op _ op => rcases localOpCount op p with eq|⟨eq,_⟩ <;> omega

end EulerianLE.LocalCertificate

namespace EulerianLE.CheckInstructions
open LocalCertificate ObservationDrain
variable {d : ℕ} {S O : Type} {code : Code d S} {s₀ : S} {out : Ctx d S → O}

abbrev At (code : Code d S) (s₀ : S) (out : Ctx d S → O) (ctx : Ctx d S) (stk : List (Frame d S)) :=
  Tree (code.prog s₀ out) 4 ⟨ctx,stk,none⟩ ctx.sig ctx.rho

private theorem firedOne {Q : Counts d} {g : Guard d} {n g' p} (h : fireFrom Q [g] 0 = some (n,g',p)) : n=0 ∧ g'=g ∧ g.select Q = some p := by
  cases e : g.select Q with
  | none => simp [fireFrom,e] at h
  | some i => simp [fireFrom,e] at h; obtain ⟨rfl,rfl,rfl⟩ := h; exact ⟨rfl,rfl,rfl⟩

theorem oneTest {P : NodeProg d O} {st : P.State} {σ ρ : Counts d} {g : Guard d} {sc : ℕ → Fin d → P.State}
    (step : P.step st = .test [g] none sc) (live : g.ports.Nonempty) (slack : ∀ i ∈ g.ports, σ i+ρ i<4)
    (next : ∀ Q p, g.select Q = some p → Tree P 4 (sc 0 p) σ (nextCount g ρ p))
    (pay : ∀ Q p, g.select Q = some p → Receipt P (sc 0 p) Q g p) : Tree P 4 st σ ρ := by
  apply Tree.test step ⟨g,by simp,live⟩ (by simpa using slack)
  · intro Q n g' p h; obtain ⟨rfl,rfl,sel⟩ := firedOne h; exact next Q p sel
  · intro Q n g' p h; obtain ⟨rfl,rfl,sel⟩ := firedOne h; exact pay Q p sel

def addN (f : Counts d) (i : Fin d) (n : ℕ) := Function.update f i (f i+n)
@[simp] theorem addZero (f : Counts d) (i : Fin d) : addN f i 0 = f := by simp [addN]
@[simp] theorem addNext (f : Counts d) (i : Fin d) (n : ℕ) : addN (inc f i) i n = addN f i (n+1) := by
  funext p; by_cases h : p=i <;> simp [addN,inc,Function.update,h] <;> omega

private theorem selOne {Q : Counts d} {i p : Fin d} {n t} (h : (Guard.mk n {i} t).select Q = some p) : p=i ∧ max n 1 ≤ Q p := by
  have ok := List.find?_some h; simp only [Bool.and_eq_true,decide_eq_true_eq,Finset.mem_singleton] at ok; exact ok

theorem takeTree {k : Code d S} {rest ctx} (i : Fin d) (n : ℕ) (space : ctx.sig i + ctx.rho i + n ≤ 4)
    (after : At code s₀ out {ctx with rho := addN ctx.rho i n} (.code k::rest)) :
    At code s₀ out ctx (.code (takeN i n k)::rest) := by
  induction n generalizing ctx with
  | zero => simpa [takeN] using after
  | succ n ih =>
    apply oneTest (g := ⟨1,{i},true⟩) rfl (by simp) (by simpa using (show ctx.sig i+ctx.rho i<4 by omega))
    · intro Q p sel; obtain ⟨rfl,_⟩ := selOne sel
      change At code s₀ out {ctx with rho := inc ctx.rho p} (.code (takeN p n k)::rest)
      apply ih; simp [inc]; omega
      simpa using after
    · intro Q p sel z _ _; exact ⟨_,.refl,le_rfl⟩

theorem recvTree {k : Code d S} {rest ctx} (i : Fin d) (n : ℕ) (space : ctx.sig i + ctx.rho i + n ≤ 4)
    (after : At code s₀ out {ctx with rho := addN ctx.rho i n} (.code k::rest)) :
    At code s₀ out ctx (.code (.recv i n k)::rest) := by
  cases n with
  | zero => apply Tree.tau rfl; simpa using after
  | succ n =>
    apply oneTest (g := ⟨n+1,{i},false⟩) rfl (by simp) (by simpa using (show ctx.sig i+ctx.rho i<4 by omega))
    · intro Q p sel; obtain ⟨rfl,_⟩ := selOne sel; exact takeTree _ _ space after
    · intro Q p sel z hs hq; obtain ⟨rfl,ready⟩ := selOne sel
      have pos : n+1 ≤ z.queue p := by rw [hq]; exact le_trans (le_max_left _ _) ready
      obtain ⟨y,_,path,_,_,_,_,_,cons,_⟩ := CheckReceive.takeRun p (n+1) hs pos
      exact ⟨y,path,by rw [cons]; simp⟩

theorem sendTree {code : Code d (Store d)} {s₀ : Store d} {out : Ctx d (Store d) → O} {k rest ctx} (i : Fin d) (n : ℕ)
    (space : ctx.sig i + ctx.rho i + n ≤ 4) (after : At code s₀ out {ctx with sig := addN ctx.sig i n} (.code k::rest)) :
    At code s₀ out ctx (.code (sendN i n k)::rest) := by
  induction n generalizing ctx with
  | zero => simpa [sendN] using after
  | succ n ih => apply Tree.send rfl (by omega); change At code s₀ out {ctx with sig := inc ctx.sig i} (.code (sendN i n k)::rest)
                 apply ih; simp [inc]; omega
                 simpa using after

end EulerianLE.CheckInstructions

namespace EulerianLE.CheckProbeLoop
open CheckProbe CheckInstructions LocalCertificate
variable {d : ℕ} {O : Type} {code : Code d (Store d)} {s₀ : Store d} {out : Ctx d (Store d) → O}

private def loop (k : Code d (Store d)) := Code.loop (fun (ctx : Ctx d (Store d)) => (firstUnclassified ctx.store).isSome) probeIter k

theorem certify {ctx : Ctx d (Store d)} {k rest} (ledger : Ledger ctx.store ctx.sig ctx.rho)
    (after : ∀ w : Ctx d (Store d), w.store.pi = ctx.store.pi → Ledger w.store w.sig w.rho → firstUnclassified w.store = none → At code s₀ out w (.code k::rest)) :
    At code s₀ out ctx (.code (loop k)::rest) := by
  cases pick : firstUnclassified ctx.store with
  | none => apply Tree.tau (by simp [Code.prog,RunState.step,bstep,loop,pick]; rfl); exact after ctx rfl ledger pick
  | some i =>
    have hi : ctx.store.pcls i = .unclassified := by simpa using List.find?_some pick
    have empty (p) (hp : ctx.store.pcls p = .unclassified) : ctx.sig p = 0 ∧ ctx.rho p = 0 := by
      have ne : p ∉ ends ctx.store.W := by rw [ledger.classified,hp]; decide
      have noL : p ∉ ctx.store.W.map Prod.fst := by rintro h; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h; exact ne (List.mem_flatMap.mpr ⟨a,ha,by simp⟩)
      have noR : p ∉ ctx.store.W.map Prod.snd := by rintro h; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h; exact ne (List.mem_flatMap.mpr ⟨a,ha,by simp⟩)
      exact ⟨by simp [ledger.sent,hp,noL],by simp [ledger.consumed,hp,noR]⟩
    let t := {ctx.store with probed := Function.update ctx.store.probed i true}
    let u : Ctx d (Store d) := ⟨t,addN ctx.sig i 2,ctx.rho⟩
    let finish : Fin d → Code d (Store d) := fun j => if j=i then Code.set (fun s : Store d => {s with pcls := Function.update s.pcls i .counting}) .done else
          .set (fun s => {s with pcls := Function.update (Function.update s.pcls i .nonCounting) j .nonCounting,W := s.W ++ [(i,j)]}) .done
    let wait : Code d (Store d) := .waitAt 2 (unclassifiedSet ctx.store) fun j => .recv j 2 (finish j)
    apply Tree.tau (by simp [Code.prog,RunState.step,bstep,loop,pick]; rfl); apply Tree.tau (by simp [Code.prog,RunState.step,bstep,probeIter,pick]; rfl)
    apply Tree.tau rfl
    apply sendTree (i := i) (n := 2) (by have h := empty i hi; change ctx.sig i + ctx.rho i + 2 ≤ 4; omega)
    change At code s₀ out u (.code wait :: .code (loop k) :: rest)
    let g : Guard d := ⟨2,unclassifiedSet ctx.store,false⟩
    have hi' : i ∈ g.ports := by simp [g,unclassifiedSet,hi]
    have room {p} (mem : p ∈ g.ports) : u.sig p + u.rho p + 2 ≤ 4 := by
      have hp : ctx.store.pcls p = .unclassified := by simpa [g,unclassifiedSet] using mem
      obtain ⟨h1,h2⟩ := empty p hp; by_cases e : p=i
      · subst p; simp [u,addN,h1,h2]
      · simp [u,addN,Function.update,e,h1,h2]
    apply oneTest (g := g) rfl ⟨i,hi'⟩ (fun p hp => by have := room hp; omega)
    · intro Q j sel; have hit := List.find?_some sel; simp only [Bool.and_eq_true,decide_eq_true_eq] at hit
      have hj : ctx.store.pcls j = .unclassified := by simpa [g,unclassifiedSet] using hit.1
      apply recvTree j 2 (room hit.1)
      let next : Ctx d (Store d) := ⟨mark ctx.store i j,addN ctx.sig i 2,addN ctx.rho j 2⟩
      have l : Ledger next.store next.sig next.rho := advance ledger i j hi hj
      have decrease : (unclassifiedSet next.store).card < (unclassifiedSet ctx.store).card := decreases _ _ _ hi
      have piSame : next.store.pi = ctx.store.pi := by simp [next,mark]; split <;> rfl
      have tailTree := certify (ctx := next) (k := k) (rest := rest) l (fun w hp => after w (hp.trans piSame))
      have resume : At code s₀ out next (.code .done :: .code (loop k) :: rest) := Tree.tau rfl tailTree
      by_cases e : j=i <;> simp only [finish,e,↓reduceIte] <;> apply Tree.tau rfl <;> simpa [next,mark,t,u,e] using resume
    · intro Q j sel z hz hq; have hit := List.find?_some sel; simp only [Bool.and_eq_true,decide_eq_true_eq] at hit
      have ready : 2 ≤ z.queue j := by rw [hq]; exact hit.2
      exact CheckReceive.recvPays j 2 hz ready
termination_by (unclassifiedSet ctx.store).card

end EulerianLE.CheckProbeLoop

namespace EulerianLE.ChunkORBudget

variable {d : ℕ} {S : Type}

def unit (i p : Fin d) : ℕ := if p = i then 1 else 0

/-- Remaining sends plus consumptions at the two ports, by program point. -/
def budget (i j : Fin d) (l : ORLine d) (p : Fin d) : ℕ :=
  let a := unit i p
  let b := unit j p
  match l with
  | .i3 | .p3 _ | .f1 _ | .p11 => 2*a + 2*b
  | .i4 | .i6 | .i11 => 2*a + b
  | .i7 | .f2 _ => a + b
  | .i8 | .i13 => a
  | .p12s => b
  | .i12 => 2*a
  | .f1s s _ => if s = i then a + 2*b else 2*a + b
  | .f2s s _ => if s = i then b else a
  | .p11s => a + 2*b
  | .p12 => 2*b
  | .ret _ => 0

/-- Remaining global number of sends (independent of which guards win). -/
def sends : ORLine d → ℕ
  | .i3 | .p3 _ | .f1 _ | .f1s _ _ | .p11 | .p11s => 2
  | .i4 | .i6 | .i7 | .i11 | .i12 | .f2 _ | .f2s _ _ | .p12 | .p12s => 1
  | _ => 0

private def Legal (i j : Fin d) : ORLine d → Prop
  | .f1 s | .f1s s _ | .f2s s _ => s = i ∨ s = j
  | _ => True

variable (i j : Fin d) (k : OrOut → Code d S) (rest : List (Frame d S))

/-- A step either reaches the return continuation (zero obligations) or the next
OR line with the certified remaining budget. No equality test on code needed. -/
private def At (stack : List (Frame d S)) (left : Fin d → ℕ) (ns : ℕ) : Prop :=
  (∃ l, stack = .orf ⟨i,j,l⟩ k :: rest ∧ Legal i j l ∧ left = budget i j l ∧ ns = sends l) ∨
  (∃ o, stack = .code (k o) :: rest ∧ left = (fun _ => 0) ∧ ns = 0)

private def Certified (ctx : Ctx d S) (l : ORLine d) : BStep d S → Prop
  | .tau c stack => c = ctx ∧ At i j k rest stack (budget i j l) (sends l)
  | .send q c stack => c.sig = Function.update ctx.sig q (ctx.sig q + 1) ∧ c.rho = ctx.rho ∧
      ∃ left ns, At i j k rest stack left ns ∧ sends l = ns+1 ∧
        ∀ p, budget i j l p = left p + unit q p
  | .block g f =>
      (∀ q ∈ g.ports, 0 < budget i j l q) ∧
      ∀ q ∈ g.ports, let nxt := f q
        nxt.1.sig = ctx.sig ∧ nxt.1.rho = (if g.take then Function.update ctx.rho q (ctx.rho q + 1) else ctx.rho) ∧
        ∃ left, At i j k rest nxt.2 left (sends l) ∧
          ∀ p, budget i j l p = left p + (if g.take then unit q p else 0)
  | _ => False

private theorem nextLine (l : ORLine d) (h : Legal i j l) :
    At i j k rest (.orf ⟨i,j,l⟩ k :: rest) (budget i j l) (sends l) :=
  Or.inl ⟨l,rfl,h,rfl,rfl⟩

private theorem certified (ctx : Ctx d S) (l : ORLine d) (ne : i ≠ j) (h : Legal i j l) :
    Certified i j k rest ctx l (orStep ctx ⟨i,j,l⟩ k rest) := by
  cases l <;> simp only [Legal] at h
  all_goals try (rcases h with rfl | rfl)
  all_goals simp only [orStep,BStep.takeAt,BStep.sendAt,Certified, true_and]
  all_goals first
    | exact Or.inr ⟨_,rfl,rfl,rfl⟩
    | (refine ⟨_,_,nextLine _ _ _ _ _ ?_,?_,?_⟩ <;> simp_all [Legal,budget,sends,unit] <;> intros <;> split_ifs <;> omega)
    | (constructor
       · intro q hq; simp only [Finset.mem_insert,Finset.mem_singleton] at hq
         first | subst q | rcases hq with rfl|rfl
         all_goals simp [budget,unit,ne,ne.symm]
       · intro q hq; simp only [Finset.mem_insert,Finset.mem_singleton] at hq
         first | subst q | rcases hq with rfl|rfl
         all_goals simp only [↓reduceIte, Bool.false_eq_true, ne, ne.symm, false_or, true_or]
         all_goals repeat' split
         all_goals simp only [true_and] at *
         all_goals refine ⟨_, nextLine _ _ _ _ _ ?_,?_⟩ <;> simp_all [Legal,budget,unit] <;> intros <;> split_ifs <;> omega)

abbrev Snapshot (d : ℕ) (S : Type) := Ctx d S × List (Frame d S)

/-- Follow a branch while its current frame is the designated OR call. A
blocked branch advances only at a selected port of its actual guard. Ignoring
queue lengths here admits *more* traces, so the budget does not assume a
particular arrival pattern or a fair scheduler. -/
def BranchMove (x y : Snapshot d S) : Prop :=
  (∃ l, x.2 = .orf ⟨i,j,l⟩ k :: rest) ∧
  match bstep x.1 x.2 with
  | .tau c stack | .send _ c stack => y = (c,stack)
  | .block g f => ∃ q ∈ g.ports, y = f q
  | _ => False

private theorem sumBump (f : Fin d → ℕ) (q : Fin d) :
    (∑ p, Function.update f q (f q + 1) p) = (∑ p, f p) + 1 := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ _), ← Finset.sum_erase_add _ f (Finset.mem_univ q), Finset.sdiff_singleton_eq_erase]; omega

private def Inv (ctx : Ctx d S) (x : Snapshot d S) := ∃ left ns,
  At i j k rest x.2 left ns ∧
  (∀ p, x.1.sig p + x.1.rho p + left p = ctx.sig p + ctx.rho p + 2*unit i p + 2*unit j p) ∧
  (∑ p, x.1.sig p) + ns = (∑ p, ctx.sig p) + 2

private theorem advance {ctx : Ctx d S} (ne : i ≠ j) {x y : Snapshot d S}
    (inv : Inv i j k rest ctx x) (mv : BranchMove i j k rest x y) : Inv i j k rest ctx y := by
  obtain ⟨c,stack⟩ := x
  obtain ⟨left,ns,atX,bal,nsum⟩ := inv
  obtain ⟨⟨l,hs⟩,step⟩ := mv; change stack = _ at hs; subst stack
  rcases atX with ⟨l',he,leg,rfl,rfl⟩|⟨_,he,_,_⟩
  · simp only [List.cons.injEq,Frame.orf.injEq,ORState.mk.injEq,and_true,true_and] at he; subst l'
    have cert := certified i j k rest c l ne leg
    change (match orStep c ⟨i,j,l⟩ k rest with
      | .tau c' st | .send _ c' st => y = (c',st)
      | .block g f => ∃ q ∈ g.ports, y = f q
      | _ => False) at step
    cases eq : orStep c ⟨i,j,l⟩ k rest with
    | finished | halt => simp [eq] at step
    | tau c' st =>
      simp only [eq] at step; subst y; rw [eq] at cert; obtain ⟨rfl,atY⟩ := cert
      exact ⟨_,_,atY,bal,nsum⟩
    | send q c' st =>
      simp only [eq] at step; subst y; rw [eq] at cert
      obtain ⟨sig,rho,rem,ns,atY,hs,hp⟩ := cert
      refine ⟨rem,ns,atY,?_,?_⟩
      · intro p; specialize bal p; specialize hp p
        dsimp only at bal ⊢; rw [sig,rho]; by_cases h : p = q <;> simp_all [unit,Function.update]
        all_goals omega
      · dsimp only at nsum ⊢; rw [sig,sumBump]; omega
    | block g f =>
      rw [eq] at cert; simp only [eq] at step; obtain ⟨q,hq,rfl⟩ := step
      obtain ⟨sig,rho,rem,atY,hp⟩ := cert.2 q hq
      refine ⟨rem,_,atY,?_,by rw [sig]; exact nsum⟩
      intro p; specialize bal p; specialize hp p; dsimp only at bal
      rw [sig,rho]; cases ht : g.take <;> by_cases h : p = q <;> simp_all [unit,Function.update]
      all_goals omega
  · simp at he

/-- At return, every OR role has sent twice in total and used each endpoint
exactly twice (counting sends plus consumptions), even for arbitrary incoming
pulses. The counters may start nonzero, as they do in the relay chunk. -/
theorem returned (ctx : Ctx d S) (role : ORRole) (ne : i ≠ j) {ctx' : Ctx d S} {o : OrOut}
    (run : Relation.ReflTransGen (BranchMove i j k rest)
      (ctx,.orf ⟨i,j,role.start⟩ k :: rest) (ctx',.code (k o) :: rest)) :
    (∑ p, ctx'.sig p) = (∑ p, ctx.sig p) + 2 ∧
    ∀ p, ctx'.sig p + ctx'.rho p = ctx.sig p + ctx.rho p +
      (if p = i then 2 else 0) + (if p = j then 2 else 0) := by
  have initial : Inv i j k rest ctx (ctx,.orf ⟨i,j,role.start⟩ k :: rest) := by
    refine ⟨_,_,nextLine i j k rest role.start (by cases role <;> trivial),?_,?_⟩
    · intro p; cases role <;> simp [ORRole.start,budget]; all_goals omega
    · cases role <;> rfl
  have extend {y} (r : Relation.ReflTransGen (BranchMove i j k rest) (ctx,.orf ⟨i,j,role.start⟩ k :: rest) y) : Inv i j k rest ctx y := by
    induction r with
    | refl => exact initial
    | tail _ mv ih => exact advance i j k rest ne ih mv
  obtain ⟨rem,ns,atY,hp,hn⟩ := extend run
  rcases atY with ⟨_,he,_,_,_⟩|⟨_,_,rfl,rfl⟩
  · simp at he
  · refine ⟨hn,?_⟩; intro p; specialize hp p
    by_cases hi : p = i <;> by_cases hj : p = j <;> simpa [unit,hi,hj] using hp

/-- Each nonconsuming OR peek asks for one pulse. Regardless of the contents
of the shared context when this branch next runs, its next guard consumes at
exactly the port just selected. Other branches' interleaving is a separate
obligation of the parallel caller. -/
theorem takeAfterPeek (ctx nextCtx : Ctx d S) (l : ORLine d) {g f} (peek : orStep ctx ⟨i,j,l⟩ k rest = .block g f)
    (readOnly : g.take = false) (q : Fin d) (mem : q ∈ g.ports) : g.need = 1 ∧
    ∃ next, bstep nextCtx (f q).2 = .block ⟨1,{q},true⟩ next := by
  cases l <;> simp [orStep,BStep.takeAt,BStep.sendAt] at peek
  all_goals obtain ⟨rfl,rfl⟩ := peek
  all_goals try contradiction
  all_goals refine ⟨rfl,?_⟩; simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  case p3 bit => cases bit <;> by_cases hi : q = i <;> by_cases hj : q = j <;> simp_all [bstep,orStep,BStep.takeAt]
  all_goals by_cases hi : q = i <;> by_cases hj : q = j <;> simp_all [bstep,orStep,BStep.takeAt]

/-- A finite execution of one branch to completion. The shared context is
chosen afresh at each instruction: this deliberately includes interleavings
with other branches which write the shared store or counters. -/
inductive Executes {d : ℕ} {S : Type} : List (Frame d S) → (Fin d → ℕ) → ℕ → Prop where
  /-- An early halt abandons other branches. Give it arbitrary charges so a
      fixed-budget certificate also excludes every reachable abort. -/
  | abort {st ctx b n} (h : bstep ctx st = .halt) : Executes st b n
  | done {st ctx} (h : bstep ctx st = .finished) : Executes st (fun _ => 0) 0
  | tau {st ctx c st' b n} (h : bstep ctx st = .tau c st') (next : Executes st' b n) : Executes st b n
  | send {st ctx c st' q b n} (h : bstep ctx st = .send q c st') (next : Executes st' b n) :
      Executes st (fun p => b p + unit q p) (n+1)
  | test {st ctx g f q b n} (h : bstep ctx st = .block g f) (mem : q ∈ g.ports) (next : Executes (f q).2 b n) :
      Executes st (fun p => b p + (if g.take then unit q p else 0)) n

def Pays {d : ℕ} {S : Type} (st : List (Frame d S)) (b : Fin d → ℕ) (n : ℕ) :=
  ∀ charged sent, Executes st charged sent → charged = b ∧ sent = n

/-- A returning OR frame can be used as a subroutine. A context write by an
unrelated branch between operations cannot invalidate the accounting. -/
theorem paysCall (ne : i ≠ j) (role : ORRole) {b : Fin d → ℕ} {n : ℕ}
    (cont : ∀ o, Pays (.code (k o) :: rest) b n) : Pays (.orf ⟨i,j,role.start⟩ k :: rest)
      (fun p => b p + (if p = i then 2 else 0) + (if p = j then 2 else 0)) (n+2) := by
  have general {st : List (Frame d S)} {charged sent} (exec : Executes st charged sent) : ∀ left ns,
      At i j k rest st left ns → charged = (fun p => b p + left p) ∧ sent = n + ns := by
    induction exec with
    | @abort st ctx b' n' h =>
      intro left ns ok; rcases ok with ⟨l,rfl,legal,rfl,rfl⟩|⟨o,rfl,rfl,rfl⟩
      · have cert := certified i j k rest ctx l ne legal; change orStep .. = _ at h; rw [h] at cert; contradiction
      · simpa using cont o _ _ (.abort h)
    | @done st ctx h =>
      intro left ns ok; rcases ok with ⟨l,rfl,legal,rfl,rfl⟩|⟨o,rfl,rfl,rfl⟩
      · have cert := certified i j k rest ctx l ne legal; change orStep .. = _ at h; rw [h] at cert; contradiction
      · simpa using cont o _ _ (.done h)
    | @tau st ctx c st' charged sent h tail ih =>
      intro left ns ok; rcases ok with ⟨l,rfl,legal,rfl,rfl⟩|⟨o,rfl,rfl,rfl⟩
      · have cert := certified i j k rest ctx l ne legal; change orStep .. = _ at h; rw [h] at cert
        exact ih _ _ cert.2
      · simpa using cont o _ _ (.tau h tail)
    | @send st ctx c st' q charged sent h tail ih =>
      intro left ns ok; rcases ok with ⟨l,rfl,legal,rfl,rfl⟩|⟨o,rfl,rfl,rfl⟩
      · have cert := certified i j k rest ctx l ne legal; change orStep .. = _ at h; rw [h] at cert
        obtain ⟨_,_,left,ns,atY,hn,hp⟩ := cert
        obtain ⟨rfl,rfl⟩ := ih _ _ atY
        simp [hp,hn,Nat.add_assoc]
      · simpa using cont o _ _ (.send h tail)
    | @test st ctx g f q charged sent h mem tail ih =>
      intro left ns ok; rcases ok with ⟨l,rfl,legal,rfl,rfl⟩|⟨o,rfl,rfl,rfl⟩
      · have cert := certified i j k rest ctx l ne legal; change orStep .. = _ at h; rw [h] at cert
        obtain ⟨_,_,left,atY,hp⟩ := cert.2 q mem
        obtain ⟨rfl,rfl⟩ := ih _ _ atY
        simp [hp,Nat.add_assoc]
      · simpa using cont o _ _ (.test h mem tail)
  intro charged sent exec
  obtain ⟨rfl,rfl⟩ := general exec _ _ (nextLine i j k rest role.start (by cases role <;> trivial))
  constructor
  · funext p; cases role <;> by_cases hp : p = i <;> by_cases hq : p = j <;> simp [budget,unit,ORRole.start,hp,hq] <;> omega
  · cases role <;> rfl

/-- A prefix may stop just before a test and reserve one operation at *any*
port of its guard. This accounts for syntactic inspection even when another
branch wins the actual test. -/
inductive Demand {d : ℕ} {S : Type} : List (Frame d S) → (Fin d → ℕ) → Prop where
  | stop {st} : Demand st (fun _ => 0)
  | inspect {st ctx g f p} (h : bstep ctx st = .block g f) (mem : p ∈ g.ports) : Demand st (unit p)
  | tau {st ctx c st' b} (h : bstep ctx st = .tau c st') (next : Demand st' b) : Demand st b
  | send {st ctx c st' q b} (h : bstep ctx st = .send q c st') (next : Demand st' b) :
      Demand st (fun p => b p + unit q p)
  | test {st ctx g f q b} (h : bstep ctx st = .block g f) (mem : q ∈ g.ports) (next : Demand (f q).2 b) :
      Demand st (fun p => b p + (if g.take then unit q p else 0))

def Covers {d : ℕ} {S : Type} (st : List (Frame d S)) (b : Fin d → ℕ) := ∀ a, Demand st a → ∀ p, a p ≤ b p

theorem coversCall (ne : i ≠ j) (role : ORRole) {b : Fin d → ℕ}
    (cont : ∀ o, Covers (.code (k o) :: rest) b) : Covers (.orf ⟨i,j,role.start⟩ k :: rest)
      (fun p => b p + (if p = i then 2 else 0) + (if p = j then 2 else 0)) := by
  have upper {st : List (Frame d S)} {charged} (ex : Demand st charged) : ∀ left ns,
      At i j k rest st left ns → ∀ p, charged p ≤ b p + left p := by
    induction ex with
    | stop => intros; exact Nat.zero_le _
    | @inspect st ctx g f q h mem =>
      intro left ns ok p; rcases ok with ⟨l,rfl,legal,rfl,rfl⟩|⟨o,rfl,rfl,rfl⟩
      · have cert := certified i j k rest ctx l ne legal; change orStep .. = _ at h; rw [h] at cert
        have pos := cert.1 q mem; by_cases eq : p = q <;> simp_all [unit] <;> omega
      · simpa using cont o _ (.inspect h mem) p
    | @tau st ctx c st' charged h tail ih =>
      intro left ns ok p; rcases ok with ⟨l,rfl,legal,rfl,rfl⟩|⟨o,rfl,rfl,rfl⟩
      · have cert := certified i j k rest ctx l ne legal; change orStep .. = _ at h; rw [h] at cert; exact ih _ _ cert.2 p
      · simpa using cont o _ (.tau h tail) p
    | @send st ctx c st' q charged h tail ih =>
      intro left ns ok p; rcases ok with ⟨l,rfl,legal,rfl,rfl⟩|⟨o,rfl,rfl,rfl⟩
      · have cert := certified i j k rest ctx l ne legal; change orStep .. = _ at h; rw [h] at cert
        obtain ⟨_,_,left,ns,atY,_,hp⟩ := cert; have := ih _ _ atY p; rw [hp]; dsimp only; omega
      · simpa using cont o _ (.send h tail) p
    | @test st ctx g f q charged h mem tail ih =>
      intro left ns ok p; rcases ok with ⟨l,rfl,legal,rfl,rfl⟩|⟨o,rfl,rfl,rfl⟩
      · have cert := certified i j k rest ctx l ne legal; change orStep .. = _ at h; rw [h] at cert
        obtain ⟨_,_,left,atY,hp⟩ := cert.2 q mem; have := ih _ _ atY p; rw [hp]; dsimp only; omega
      · simpa using cont o _ (.test h mem tail) p
  intro charged ex p; have h := upper ex _ _ (nextLine i j k rest role.start (by cases role <;> trivial)) p
  cases role <;> by_cases hi : p=i <;> by_cases hj : p=j <;> simp_all [unit,budget,ORRole.start] <;> omega

end EulerianLE.ChunkORBudget

namespace EulerianLE.RelayBranchBudget
open ChunkORBudget
variable {d : ℕ} {S : Type}
private abbrev Stack (d : ℕ) (S : Type) := List (Frame d S)

private theorem pureStep {st : Stack d S} {b n} (h : ∀ ctx, ∃ c st', bstep ctx st = .tau c st' ∧ Pays st' b n) : Pays st b n := by
  intro _ _ ex; cases ex with
  | @abort _ ctx _ _ eq | @done _ ctx eq | @send _ ctx _ _ _ _ _ eq _ | @test _ ctx _ _ _ _ _ eq _ _ => obtain ⟨_,_,e,_⟩ := h ctx; rw [e] at eq; contradiction
  | @tau _ ctx _ _ _ _ eq tail => obtain ⟨_,_,e,pay⟩ := h ctx; rw [e] at eq; cases eq; exact pay _ _ tail

private theorem empty : Pays ([] : Stack d S) (fun _ => 0) 0 := by
  intro _ _ h; cases h <;> simp_all [bstep]
private theorem doneCode : Pays ([.code .done] : Stack d S) (fun _ => 0) 0 :=
  pureStep fun _ => ⟨_,_,rfl,empty⟩

private theorem paysSend (p : Fin d) {k : Code d S} {b n} (h : Pays [.code k] b n) :
    Pays [.code (.send p k)] (fun q => b q + unit p q) (n+1) := by
  intro _ _ ex; cases ex with
  | abort eq | done eq | tau eq | test eq => simp [bstep,BStep.sendAt] at eq
  | send eq tail => simp [bstep,BStep.sendAt] at eq; obtain ⟨rfl,rfl,rfl⟩ := eq; obtain ⟨rfl,rfl⟩ := h _ _ tail; exact ⟨rfl,rfl⟩

private theorem paysBlock {st : Stack d S} {b n} (h : ∀ ctx, ∃ (g : Guard d) (f : Fin d → Ctx d S × Stack d S), bstep ctx st = .block g f ∧
    ∀ q ∈ g.ports, ∃ left, Pays (f q).2 left n ∧ ∀ p, b p = left p + (if g.take then unit q p else 0)) : Pays st b n := by
  intro _ _ ex; cases ex with
  | @abort _ ctx _ _ eq | @done _ ctx eq | @tau _ ctx _ _ _ _ eq _ | @send _ ctx _ _ _ _ _ eq _ => obtain ⟨_,_,e,_⟩ := h ctx; rw [e] at eq; contradiction
  | @test _ ctx _ _ q _ _ eq mem tail =>
    obtain ⟨_,_,e,pay⟩ := h ctx; rw [e] at eq; cases eq
    obtain ⟨left,ok,hp⟩ := pay q mem; obtain ⟨rfl,rfl⟩ := ok _ _ tail; exact ⟨funext (fun p => (hp p).symm),rfl⟩

def bump (i j : Fin d) (m : ℕ) : Fin d → ℕ := fun p => m*unit i p + m*unit j p
private theorem bumpSwap (i j : Fin d) (m : ℕ) : bump i j m = bump j i m := by funext p; exact Nat.add_comm _ _
private theorem forward (i j : Fin d) (k : Code d S) (m n) (pay : Pays [.code k] (bump i j m) n) :
    Pays [.code (.consumeAt {i,j} fun s => .send (if s = i then j else i) k)] (bump i j (m+1)) (n+1) := by
  apply paysBlock; intro ctx; refine ⟨_,_,rfl,?_⟩; intro q mem
  change q ∈ ({i,j} : Finset (Fin d)) at mem
  refine ⟨_,paysSend (if q = i then j else i) pay,?_⟩
  intro p; simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with mem|mem <;> subst q <;> by_cases eq : i = j <;> by_cases hi : p = i <;> by_cases hj : p = j <;>
    simp_all [bump,unit,eq_comm] <;> omega

theorem callRole (a : Fin d × Fin d) (i j : Fin d) (ne : i ≠ j) (role : ORRole) :
    Pays [.code (.orCall role i j (fun o => .set (setOut a o) .done))] (bump i j 2) 2 := by
  apply pureStep; intro ctx; refine ⟨_,_,rfl,?_⟩
  have ret (o : OrOut) : Pays (d := d) [.code (.set (setOut a o) .done)] (fun _ => 0) 0 :=
    pureStep fun _ => ⟨_,_,rfl,doneCode⟩
  have pay := paysCall i j _ [] ne role ret
  convert pay using 1
  funext p; by_cases hi : p=i <;> by_cases hj : p=j <;> simp [bump,unit,hi,hj]

private abbrev call (a : Fin d × Fin d) (i j : Fin d) (ne : i ≠ j) (bit : Bool) := callRole a i j ne (.participant bit)

/-- Two forwards, then a participant OR call. The branch may reverse its OR
orientation, and read a shared store written by other branches. Its completed
trace always contributes four sends in all and four actions per endpoint. -/
theorem relayPays (i j : Fin d) (ne : i ≠ j) :
    Pays [.code (relayBranch (i,j))] (fun p => (if p=i then 4 else 0) + (if p=j then 4 else 0)) 4 := by
  suffices h : Pays [.code (relayBranch (i,j))] (bump i j 4) 4 by
    convert h using 1; funext p; by_cases hi : p=i <;> by_cases hj : p=j <;> simp [bump,unit,hi,hj]
  unfold relayBranch
  apply forward i j _ 3 3; apply forward i j _ 2 2
  apply pureStep; intro ctx; refine ⟨_,_,rfl,?_⟩
  dsimp only; split
  · apply pureStep; intro v; refine ⟨_,_,rfl,?_⟩; rw [bumpSwap i j]; exact call (i,j) j i ne.symm false
  · apply pureStep; intro v; refine ⟨_,_,rfl,?_⟩
    apply paysBlock; intro w; refine ⟨_,_,rfl,?_⟩; intro q _; refine ⟨bump i j 2,?_,by simp⟩
    apply pureStep; intro u; refine ⟨_,_,rfl,?_⟩
    split <;> simp [ne,ne.symm] <;> first | exact call (i,j) i j ne _ | (rw [bumpSwap i j]; exact call (i,j) j i ne.symm _)

private theorem pureCover {st : Stack d S} {b} (h : ∀ ctx, ∃ c st', bstep ctx st = .tau c st' ∧ Covers st' b) : Covers st b := by
  intro _ ex p; cases ex with
  | stop => exact Nat.zero_le _
  | @inspect _ ctx _ _ _ eq _ | @send _ ctx _ _ _ _ eq _ | @test _ ctx _ _ _ _ eq _ _ => obtain ⟨_,_,e,_⟩ := h ctx; rw [e] at eq; contradiction
  | @tau _ ctx _ _ _ eq tail => obtain ⟨_,_,e,pay⟩ := h ctx; rw [e] at eq; cases eq; exact pay _ tail p

private theorem sendCover (q : Fin d) {k : Code d S} {b} (h : Covers [.code k] b) :
    Covers [.code (.send q k)] (fun p => b p + unit q p) := by
  intro _ ex p; cases ex with
  | stop => exact Nat.zero_le _
  | inspect eq | tau eq | test eq => simp [bstep,BStep.sendAt] at eq
  | send eq tail => simp [bstep,BStep.sendAt] at eq; obtain ⟨rfl,rfl,rfl⟩ := eq; exact Nat.add_le_add_right (h _ tail p) _

private theorem blockCover {st : Stack d S} {b} (h : ∀ ctx, ∃ (g : Guard d) (f : Fin d → Ctx d S × Stack d S), bstep ctx st = .block g f ∧
    (∀ q ∈ g.ports, 0 < b q) ∧ ∀ q ∈ g.ports, ∃ left, Covers (f q).2 left ∧ ∀ p, b p = left p + (if g.take then unit q p else 0)) : Covers st b := by
  intro _ ex p; cases ex with
  | stop => exact Nat.zero_le _
  | @tau _ ctx _ _ _ eq _ | @send _ ctx _ _ _ _ eq _ => obtain ⟨_,_,e,_⟩ := h ctx; rw [e] at eq; contradiction
  | @inspect _ ctx _ _ q eq mem =>
    obtain ⟨_,_,e,pos,_⟩ := h ctx; rw [e] at eq; cases eq; by_cases he : p=q
    · subst p; simp [unit]; exact Nat.succ_le_of_lt (pos q mem)
    · simp [unit,he]
  | @test _ ctx _ _ q _ eq mem tail =>
    obtain ⟨_,_,e,_,pay⟩ := h ctx; rw [e] at eq; cases eq; obtain ⟨left,ok,hp⟩ := pay q mem
    rw [hp]; exact Nat.add_le_add_right (ok _ tail p) _

private theorem fwdCover (i j : Fin d) {k : Code d S} (m : ℕ) (pay : Covers [.code k] (bump i j m)) :
    Covers [.code (.consumeAt {i,j} fun s => .send (if s = i then j else i) k)] (bump i j (m+1)) := by
  apply blockCover; intro ctx; refine ⟨_,_,rfl,?_,?_⟩
  · intro q mem; change q ∈ ({i,j} : Finset _) at mem
    rcases Finset.mem_insert.mp mem with e|e <;> simp_all [bump,unit]
  · intro q mem; change q ∈ ({i,j} : Finset _) at mem
    refine ⟨_,sendCover _ pay,?_⟩; intro p; simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with mem|mem <;> subst q <;> by_cases eq : i=j <;> by_cases hi : p=i <;> by_cases hj : p=j <;> simp_all [bump,unit,eq_comm] <;> omega

theorem coverRole (a : Fin d × Fin d) (i j : Fin d) (ne : i ≠ j) (role : ORRole) :
    Covers [.code (.orCall role i j (fun o => .set (setOut a o) .done))] (bump i j 2) := by
  have nilCover : Covers ([] : Stack d (Store d)) (fun _ => 0) := by intro _ ex p; cases ex <;> simp_all [bstep]
  have ret (o : OrOut) : Covers (d := d) [.code (.set (setOut a o) .done)] (fun _ => 0) :=
    pureCover fun _ => ⟨_,_,rfl,pureCover fun _ => ⟨_,_,rfl,nilCover⟩⟩
  apply pureCover; intro ctx; refine ⟨_,_,rfl,?_⟩
  convert coversCall i j _ [] ne role ret using 1
  funext p; by_cases hi : p=i <;> by_cases hj : p=j <;> simp [bump,unit,hi,hj]

private abbrev callCover (a : Fin d × Fin d) (i j : Fin d) (ne : i ≠ j) (bit : Bool) := coverRole a i j ne (.participant bit)

theorem relayCovers (i j : Fin d) (ne : i ≠ j) :
    Covers [.code (relayBranch (i,j))] (fun p => (if p=i then 4 else 0) + (if p=j then 4 else 0)) := by
  suffices h : Covers [.code (relayBranch (i,j))] (bump i j 4) by
    convert h using 1; funext p; by_cases hi : p=i <;> by_cases hj : p=j <;> simp [bump,unit,hi,hj]
  unfold relayBranch; apply fwdCover i j 3; apply fwdCover i j 2
  apply pureCover; intro ctx; refine ⟨_,_,rfl,?_⟩; dsimp only; split
  · apply pureCover; intro v; refine ⟨_,_,rfl,?_⟩; rw [bumpSwap i j]; exact callCover _ _ _ ne.symm _
  · apply pureCover; intro v; refine ⟨_,_,rfl,?_⟩
    apply blockCover; intro w; refine ⟨_,_,rfl,?_,?_⟩
    · intro q mem; change q ∈ ({i,j} : Finset _) at mem; rcases Finset.mem_insert.mp mem with e|e <;> simp_all [bump,unit]
    · intro q _; refine ⟨bump i j 2,?_,by simp⟩
      apply pureCover; intro u; refine ⟨_,_,rfl,?_⟩; split <;> simp [ne,ne.symm] <;> first | exact callCover _ _ _ ne _ | (rw [bumpSwap i j]; exact callCover _ _ _ ne.symm _)

end EulerianLE.RelayBranchBudget

namespace EulerianLE.RelayPeek
open BranchProgress ObservationDrain
variable {d : ℕ} {S : Type}

def Pledge (g : Guard d) (f : Fin d → Ctx d S × Stack d S) := ∀ (Q : Fin d → ℕ) p, g.select Q = some p →
  g.take = false → ∃ n, Claim Q p n (f p).2

inductive Well : Stack d S → Prop where
  | mk {st} (peek : ∀ ctx g f, bstep ctx st = .block g f → Pledge g f)
       (tau : ∀ ctx c t, bstep ctx st = .tau c t → Well t)
       (send : ∀ ctx i c t, bstep ctx st = .send i c t → Well t)
       (test : ∀ ctx g f, bstep ctx st = .block g f → ∀ p ∈ g.ports, Well (f p).2) : Well st

private def Next : BStep d S → Prop
  | .tau _ t | .send _ _ t => Well t
  | .block g f => Pledge g f ∧ ∀ p ∈ g.ports, Well (f p).2
  | _ => True

theorem make {st : Stack d S} (h : ∀ ctx, Next (bstep ctx st)) : Well st := by
  constructor
  · intro ctx g f he; have hh := h ctx; rw [he] at hh; exact hh.1
  · intro ctx c t he; have hh := h ctx; rw [he] at hh; exact hh
  · intro ctx i c t he; have hh := h ctx; rw [he] at hh; exact hh
  · intro ctx g f he; have hh := h ctx; rw [he] at hh; exact hh.2

private theorem selectedOK {g : Guard d} {Q : Fin d → ℕ} {p} (h : g.select Q = some p) : p ∈ g.ports ∧ max g.need 1 ≤ Q p := by
  have ok := List.find?_some h; simpa only [Bool.and_eq_true,decide_eq_true_eq] using ok

private theorem singleton {p : Fin d} (Q : Fin d → ℕ) (pos : 1 ≤ Q p) : (Guard.mk 1 {p} true).select Q = some p := by
  unfold Guard.select
  have mem := List.mem_finRange p
  cases h : (List.finRange d).find? (fun q => decide (q ∈ ({p} : Finset _)) && decide (max 1 1 ≤ Q q)) with
  | none => have contra := List.find?_eq_none.mp h p mem; simp [pos] at contra
  | some q => have ok := List.find?_some h; simp at ok; rw [ok.1]

private theorem orPledge (i j : Fin d) (l : ORLine d) (k : OrOut → Code d S) (rest : Stack d S) (ctx : Ctx d S)
    {g f} (he : orStep ctx ⟨i,j,l⟩ k rest = .block g f) : Pledge g f := by
  intro Q p sel ht; obtain ⟨mem,len⟩ := selectedOK sel
  refine ⟨1,?_⟩; intro w r _ keep
  obtain ⟨_,next,h⟩ := ChunkORBudget.takeAfterPeek i j k rest ctx w l he ht p mem
  rw [h]; exact ⟨singleton r (by omega),Or.inl rfl⟩

theorem orWell (i j : Fin d) (k : OrOut → Code d S) (rest : Stack d S)
    (ret : ∀ o, Well (.code (k o)::rest)) (l : ORLine d) : Well (.orf ⟨i,j,l⟩ k :: rest) := by
  have down (m : ORLine d) (lt : depth m < depth l) := orWell i j k rest ret m
  apply make; intro ctx; have pledge := @orPledge d S i j l k rest ctx; cases l with
  | ret o => exact ret o
  | i3 | i7 | i12 | f1s | f2s | p11s | p12s => apply down; simp [depth]
  | i4 | i6 | i8 | i11 | i13 | p3 | f1 | f2 | p11 | p12 =>
    constructor
    · exact pledge rfl
    · intro p hp; dsimp [bstep,orStep,BStep.takeAt]; try split_ifs
      all_goals apply down; simp [depth]
termination_by depth l

private def call (a : Fin d × Fin d) (i j : Fin d) (bit : Bool) : Code d (Store d) :=
  .orCall (.participant bit) i j fun o => .set (setOut a o) .done
private theorem callWell (a : Fin d × Fin d) (i j : Fin d) (bit : Bool) : Well [.code (call a i j bit)] := by
  apply make; intro ctx; apply orWell; intro o; apply make; intro w; apply make; intro u; apply make; intro _; trivial

private theorem callClaim (a : Fin d × Fin d) (i j p : Fin d) (bit : Bool) (Q : Fin d → ℕ)
    (sel : (Guard.mk 1 {i,j} false).select Q = some p) : Claim Q p 3 [.code (call a i j bit)] := by
  intro ctx r le eq w t le' eq'; have h := selectShrink sel (fun x => (le' x).trans (le x)) (eq'.trans eq)
  refine ⟨h,Or.inr ?_⟩
  intro u next _ keep
  obtain ⟨_,_,hh⟩ := ChunkORBudget.takeAfterPeek i j (fun o => .set (setOut a o) .done) [] w u (.p3 bit) rfl rfl p (selectedOK h).1
  rw [hh]; exact ⟨singleton next (by have := (selectedOK h).2; omega),Or.inl rfl⟩

private theorem forward (i j : Fin d) {k : Code d S} (ok : Well [.code k]) :
    Well [.code (.consumeAt {i,j} fun s => .send (if s=i then j else i) k)] := by
  apply make; intro ctx; constructor
  · intro _ _ _ h; contradiction
  · intro q _; apply make; intro _; exact ok

theorem relayWell (a : Fin d × Fin d) : Well [.code (relayBranch a)] := by
  obtain ⟨i,j⟩ := a; unfold relayBranch; apply forward; apply forward; apply make; intro ctx
  dsimp [bstep,Next]; split
  · apply make; intro _; exact callWell _ _ _ _
  · apply make; intro _; apply make; intro _; constructor
    · intro Q p sel _; refine ⟨4,?_⟩; intro w r le eq
      apply callClaim; have sel' := selectShrink sel le eq
      by_cases a : ctx.sig i = 2 <;> by_cases b : i=j <;> simp_all [Finset.pair_comm]
    · intro p _; apply make; intro _; exact callWell _ _ _ _

end EulerianLE.RelayPeek

namespace EulerianLE.RelayLedger
open ChunkORBudget ChunkParallel
variable {d : ℕ}
private abbrev Stk (d : ℕ) := List (Frame d (Store d))
def due (a : Fin d × Fin d) (p : Fin d) := (if p = a.1 then 4 else 0) + (if p = a.2 then 4 else 0)
structure Cell (a : Fin d × Fin d) (st : Stk d) (used : Fin d → ℕ) (sent : ℕ) : Prop where
  exactPay : ∀ rem n, Executes st rem n → (∀ p, used p + rem p = due a p) ∧ sent + n = 4
  safe : ∀ charge, Demand st charge → ∀ p, used p + charge p ≤ due a p
  well : RelayPeek.Well st

inductive Book : Pairs d → List (Stk d) → (Fin d → ℕ) → ℕ → Prop where
  | nil : Book [] [] (fun _ => 0) 0
  | cons {a as st bs u v m n} (cell : Cell a st u m) (tail : Book as bs v n) :
      Book (a :: as) (st :: bs) (fun p => u p + v p) (m+n)

private theorem startBook (as : Pairs d) (dis : ∀ a ∈ as, a.1 ≠ a.2) :
    Book as ((as.map relayBranch).map fun c => [.code c]) (fun _ => 0) 0 := by
  induction as with
  | nil => exact .nil
  | cons a as ih =>
    obtain ⟨i,j⟩ := a
    have h := RelayBranchBudget.relayPays i j (dis (i,j) List.mem_cons_self)
    have cell : Cell (i,j) [.code (relayBranch (i,j))] (fun _ => 0) 0 := by
      constructor
      · intro rem n ex; obtain ⟨rfl,rfl⟩ := h _ _ ex; simp [due]
      · simpa [due,Covers] using RelayBranchBudget.relayCovers i j (dis (i,j) List.mem_cons_self)
      · exact RelayPeek.relayWell _
    exact Book.cons cell (ih fun a ha => dis _ (List.mem_cons_of_mem _ ha))

theorem updateBook {as bs u n} (h : Book as bs u n) {j : ℕ} {st st' : Stk d} (sel : bs[j]? = some st)
    (chg : Fin d → ℕ) (delta : ℕ)
    (move : ∀ a v m, Cell a st v m → Cell a st' (fun p => v p + chg p) (m+delta)) :
    Book as (bs.set j st') (fun p => u p + chg p) (n+delta) := by
  induction h generalizing j with
  | nil => simp at sel
  | @cons a as s bs v w m n ok tl ih =>
    cases j with
    | zero => simp at sel; subst s
              convert Book.cons (move a v m ok) tl using 1 <;> first | (funext p; dsimp; omega) | omega | rfl
    | succ j => simpa [Nat.add_assoc] using Book.cons ok (ih sel)

theorem noAbort {as : Pairs d} {bs u n} (h : Book as bs u n) {j : ℕ} {ctx} (sel : Pick ctx bs j .halt) : False := by
  obtain ⟨st,hst,eq⟩ := sel
  induction h generalizing j with
  | nil => simp at hst
  | cons ok _ ih => cases j with
    | zero => simp at hst; subst st; have bad := (ok.exactPay (fun _ => 0) 5 (.abort eq)).2; omega
    | succ j => exact ih hst

theorem whole {as : Pairs d} {bs u n} (h : Book as bs u n) (empty : ∀ st ∈ bs, st = []) :
    n = 4*as.length ∧ ∀ p, u p = 4*((as.flatMap fun a => [a.1,a.2]).count p) := by
  induction h with
  | nil => simp
  | @cons a as st bs u v m n ok _ ih =>
    obtain rfl := empty st List.mem_cons_self
    have ex : Executes ([] : Stk d) (fun _ => 0) 0 := .done (ctx := ⟨Store.fresh (.none,[]),fun _ => 0,fun _ => 0⟩) rfl
    obtain ⟨hu,hm⟩ := ok.exactPay _ _ ex; obtain ⟨hn,hv⟩ := ih (fun st hs => empty st (List.mem_cons_of_mem _ hs))
    constructor
    · simp_all; omega
    · intro p; specialize hu p; change u p + v p = _; rw [hv]; by_cases hi : p = a.1 <;> by_cases hj : p = a.2 <;> simp_all [due,eq_comm] <;> omega

private def Glob (as : Pairs d) (bs : List (Stk d)) {P : NodeProg d (ChunkIO d)} (c : LConfig P) :=
  Book as bs (fun p => c.sent p + c.consumed p) (∑ p, c.sent p)

private def Out (ctx : Ctx d (Store d)) := (ctx.store.result,ctx.store.pi)
private abbrev Prog (x : ChunkIO d) := chunkProg d .relay x
private def Final {x : ChunkIO d} (c : LConfig (Prog x)) :=
  (∑ p, c.sent p) = 4*x.2.length ∧ ∀ p, c.sent p + c.consumed p = 4*((x.2.flatMap fun a => [a.1,a.2]).count p)

private theorem finishStep {x : ChunkIO d} {c z : LConfig (Prog x)} {ctx main bs}
    (hs : c.status = .running ⟨ctx,main,some bs⟩) (book : Glob x.2 bs c) (op : c.opStep = some z) :
    (∃ ctx', z.status = .running ⟨ctx',main,none⟩ ∧ Final z) ∨
    ∃ ctx' bs', z.status = .running ⟨ctx',main,some bs'⟩ ∧ Glob x.2 bs' z := by
  let st : (Prog x).State := ⟨ctx,main,some bs⟩
  change c.status = .running st at hs
  have ins : Dispatch ctx main bs Out ((Prog x).step st) := dispatch ..
  simp only [LConfig.opStep,hs] at op; generalize hi : (Prog x).step st = instr at ins op
  cases ins with
  | join empty => cases Option.some.inj op; exact Or.inl ⟨_,rfl,whole book empty⟩
  | halt _ pick => exact (noAbort book pick).elim
  | tau j c' s pick =>
    obtain ⟨st,hst,eq⟩ := pick; cases Option.some.inj op
    have h := updateBook book hst (st' := s) (fun _ => 0) 0 (fun a v m ok => ⟨fun _ _ ex => by simpa using ok.exactPay _ _ (.tau eq ex),fun _ ex p => by simpa using ok.safe _ (.tau eq ex) p,by obtain ⟨_,ht,_,_⟩ := ok.well; exact ht _ _ _ eq⟩)
    exact Or.inr ⟨_,_,rfl,by simpa [Glob] using h⟩
  | send j i c' s pick =>
    obtain ⟨st,hst,eq⟩ := pick; cases Option.some.inj op
    have h := updateBook book hst (st' := s) (unit i) 1 (fun a v m ok => by
      constructor
      · intro b n ex; obtain ⟨hp,hn⟩ := ok.exactPay _ _ (.send eq ex); exact ⟨fun p => by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hp p,by omega⟩
      · intro b ex p; simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ok.safe _ (.send eq ex) p
      · obtain ⟨_,_,ht,_⟩ := ok.well; exact ht _ _ _ _ eq)
    right; refine ⟨_,_,rfl,?_⟩; unfold Glob; dsimp only
    convert h using 1
    · funext p; by_cases he : p=i <;> simp [Function.update,unit,he] <;> omega
    · rw [Finset.sum_update_of_mem (Finset.mem_univ i), ← Finset.sum_erase_add _ c.sent (Finset.mem_univ i),Finset.sdiff_singleton_eq_erase]; omega
  | test gs sc _ win =>
    cases hf : fireFrom c.queue gs 0 with
    | none => simp [hf] at op
    | some triple =>
      obtain ⟨n,g,p⟩ := triple; obtain ⟨mem,j,f,⟨st,hs',eq⟩,hsc⟩ := win _ _ _ _ hf
      let chg := fun q => if g.take then unit p q else 0
      have h := updateBook book hs' (st' := (f p).2) chg 0 (fun a v m ok => by
        constructor
        · intro b n ex; obtain ⟨hp,hn⟩ := ok.exactPay _ _ (.test eq mem ex); exact ⟨fun q => by simpa [chg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hp q,by omega⟩
        · intro b ex q; simpa [chg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ok.safe _ (.test eq mem ex) q
        · obtain ⟨_,_,_,ht⟩ := ok.well; exact ht _ _ _ eq p mem)
      cases ht : g.take <;> simp [hf,ht,hsc] at op <;> subst z <;> right <;> refine ⟨_,_,rfl,?_⟩
      · simpa [Glob,chg,ht] using h
      · simp only [Nat.add_zero] at h; unfold Glob; dsimp only; convert h using 1; funext q; by_cases he : q=p <;> simp [Function.update,chg,unit,ht,he] <;> omega

private abbrev CodeT (d : ℕ) := Code d (Store d)
private def setResult (s : Store d) := {s with result := .nonLeader}
private def decideEnd : CodeT d := .get fun ctx => if ctx.store.term then .set setResult .halt else .done
private def afterJoin : CodeT d := .set afterRelay decideEnd
private def makeBranches : CodeT d := .get fun ctx => .par (ctx.store.pi.map relayBranch) afterJoin
private def freshCtx (x : ChunkIO d) : Ctx d (Store d) := ⟨Store.fresh x,fun _ => 0,fun _ => 0⟩
private def Zero {x : ChunkIO d} (c : LConfig (Prog x)) := ∀ p, c.sent p = 0 ∧ c.consumed p = 0

private inductive After : Stk d → Prop where
  | join : After [.code afterJoin]
  | decide : After [.code decideEnd]
  | set : After [.code (.set setResult .halt)]
  | halt : After [.code .halt]
  | done : After [.code .done]
  | empty : After []

private inductive Shape (x : ChunkIO d) (c : LConfig (Prog x)) : Prop where
  | asleep (hs : c.status = .asleep) (zero : Zero c)
  | start (hs : c.status = .running (Prog x).init) (zero : Zero c)
  | reset (hs : c.status = .running ⟨freshCtx x,[.code (.resetCounters makeBranches)],none⟩) (zero : Zero c)
  | get (hs : c.status = .running ⟨freshCtx x,[.code makeBranches],none⟩) (zero : Zero c)
  | fork (hs : c.status = .running ⟨freshCtx x,[.code (.par (x.2.map relayBranch) afterJoin)],none⟩) (zero : Zero c)
  | par (ctx bs) (hs : c.status = .running ⟨ctx,[.code afterJoin],some bs⟩) (book : Glob x.2 bs c) (fuel : ∃ n, BranchProgress.Capacity bs n)
  | after (ctx stk) (hs : c.status = .running ⟨ctx,stk,none⟩) (code : After stk) (fin : Final c)
  | completed (o) (hs : c.status = .completed o) (fin : Final c)

private theorem distinct {as : Pairs d} (hp : IsPairing as) : ∀ a ∈ as, a.1 ≠ a.2 := by
  have nd : (as.flatMap fun a => [a.1,a.2]).Nodup := hp.nodup_iff.mpr (List.nodup_finRange _)
  intro a ha; have := List.nodup_flatMap.mp nd |>.1 a ha; simpa using this

private theorem stable {x : ChunkIO d} (hp : IsPairing x.2) {c z : LConfig (Prog x)} (inv : Shape x c)
    (st : LStep _ c z) : Shape x z := by
  cases st with
  | wake hw => cases inv with
    | asleep _ zero => exact .start rfl zero
    | _ => simp_all
  | deliver i _ => cases inv with
    | asleep hs zero => exact .asleep hs zero
    | start hs zero => exact .start hs zero
    | reset hs zero => exact .reset hs zero
    | get hs zero => exact .get hs zero
    | fork hs zero => exact .fork hs zero
    | par ctx bs hs book fuel => exact .par ctx bs hs book fuel
    | after ctx stk hs code fin => exact .after ctx stk hs code fin
    | completed o hs fin => exact .completed o hs fin
  | op _ op => cases inv with
    | asleep hs _ | completed _ hs _ => simp [LConfig.opStep,hs] at op
    | start hs zero | reset hs zero | get hs zero =>
      rw [LConfig.opStep,hs] at op; change some _ = some z at op; cases Option.some.inj op
      first | exact .reset rfl zero | exact .get rfl zero | exact .fork rfl zero
    | fork hs zero =>
      rw [LConfig.opStep,hs] at op; change some _ = some z at op; cases Option.some.inj op
      refine Shape.par _ _ rfl ?_ ⟨_,BranchProgress.initial _⟩; unfold Glob; dsimp only
      have hs0 p := (zero p).1; have hc0 p := (zero p).2
      simpa [hs0,hc0] using startBook x.2 (distinct hp)
    | par ctx bs hs book fuel =>
      rcases finishStep hs book op with ⟨ctx',hs',fin⟩|⟨ctx',bs',hs',book'⟩
      · exact .after ctx' _ hs' .join fin
      · obtain ⟨n,hn⟩ := fuel
        refine .par ctx' bs' hs' book' ?_
        rcases BranchProgress.advance (code := chunkCode d .relay) (s₀ := Store.fresh x) (out := Out) hn hs op with h|⟨m,_,w,b,h,hm⟩
        · rw [hs'] at h; cases h
        · rw [hs'] at h; cases h; exact ⟨m,hm⟩
    | after ctx stk hs code fin =>
      cases code with
      | decide =>
        rw [LConfig.opStep,hs] at op; change some _ = some z at op; cases Option.some.inj op
        refine Shape.after _ _ rfl ?_ ?_
        · cases ht : ctx.store.term <;> simp [decideEnd,ht] <;> first | exact .set | exact .done
        · exact fin
      | join | set | done | halt | empty =>
        rw [LConfig.opStep,hs] at op; change some _ = some z at op; cases Option.some.inj op
        first | exact .after _ _ rfl .decide fin | exact .after _ _ rfl .halt fin | exact .after _ _ rfl .empty fin | exact .completed _ rfl fin

private theorem invariant {x : ChunkIO d} (hp : IsPairing x.2) {c : LConfig (Prog x)} (hr : LReach _ c) : Shape x c := by
    induction hr with
    | refl => exact .asleep rfl (fun _ => ⟨rfl,rfl⟩)
    | tail _ st ih => exact stable hp ih st
private theorem finished {x : ChunkIO d} (hp : IsPairing x.2) {c : LConfig (Prog x)} (hr : LReach _ c)
    (done : c.status.isDone = true) : Final c := by
  cases invariant hp hr with
  | completed _ _ fin => exact fin
  | _ => simp_all [Status.isDone]

/-- Every completed Relay node used four operations at each port and sent four
pulses per input pair. Orientations and simultaneous arrivals need not be fixed. -/
theorem completed {x : ChunkIO d} (hp : IsPairing x.2) {c : LConfig (chunkProg d .relay x)}
    (hr : LReach _ c) (done : c.status.isDone = true) : (∑ p, c.sent p) = 4*x.2.length ∧
    ∀ p, c.sent p + c.consumed p = 4 := by
  obtain ⟨hs,hu⟩ := finished hp hr done
  exact ⟨hs,fun p => by rw [hu,hp.count_eq p,List.count_finRange]⟩

theorem localCond1 (x : ChunkIO d) (hp : IsPairing x.2) : LocalCond1 (chunkProg d .relay x) := by
  intro c hr hd; obtain ⟨hs,hu⟩ := completed hp hr hd
  have len (as : Pairs d) : (as.flatMap fun a => [a.1,a.2]).length = 2*as.length := by
    induction as with | nil => rfl | cons a as ih => simp [ih]; omega
  have hdg := hp.length_eq; rw [len,List.length_finRange] at hdg
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl fun p _ => hu p
  simp [Finset.sum_add_distrib] at total; omega

private def CanFinish {x : ChunkIO d} (c : LConfig (Prog x)) :=
  ∃ z, Relation.ReflTransGen (LStep _) c z ∧ z.status.isDone = true

private theorem firstOp {x : ChunkIO d} {c z : LConfig (Prog x)} (op : c.opStep = some z) (rest : CanFinish z) : CanFinish c := by
  obtain ⟨y,m,ok⟩ := rest; exact ⟨y,m.head (.op _ _ op),ok⟩

private theorem goTau {x : ChunkIO d} {st st' : (Prog x).State} {c : LConfig (Prog x)}
    (hs : c.status = .running st) (step : (Prog x).step st = .tau st')
    (rest : ∀ a : LConfig (Prog x), a.status = .running st' → CanFinish a) : CanFinish c := by
  apply firstOp (z := {c with status := .running st'}) _ (rest _ rfl); simp [LConfig.opStep,hs,step]

private theorem goComplete {x : ChunkIO d} {st : (Prog x).State} {c : LConfig (Prog x)} {o}
    (hs : c.status = .running st) (step : (Prog x).step st = .complete o) : CanFinish c := by
  apply firstOp (z := {c with status := .completed o}) _ ⟨_,.refl,rfl⟩; simp [LConfig.opStep,hs,step]

private theorem afterFinish {x : ChunkIO d} {c : LConfig (Prog x)} {ctx stk}
    (hs : c.status = .running ⟨ctx,stk,none⟩) (endCode : After stk) : CanFinish c := by
  have simple {t : Ctx d (Store d)} {a : LConfig (Prog x)} {ss : Stk d}
      (state : a.status = .running ⟨t,ss,none⟩) (shape : ss = [.code .halt] ∨ ss = [.code .done] ∨ ss = []) : CanFinish a := by
    rcases shape with rfl|rfl|rfl
    · exact goComplete state rfl
    · apply goTau state rfl; intro z hz; exact goComplete hz rfl
    · exact goComplete state rfl
  have setEnd {t} {a : LConfig (Prog x)} (state : a.status = .running ⟨t,[.code (.set setResult .halt)],none⟩) : CanFinish a := by
    apply goTau state rfl; intro z hz; exact simple hz (Or.inl rfl)
  have decEnd {t} {a : LConfig (Prog x)} (state : a.status = .running ⟨t,[.code decideEnd],none⟩) : CanFinish a := by
    apply goTau state rfl; intro z hz
    change z.status = .running ⟨t,[.code (if t.store.term then .set setResult .halt else .done)],none⟩ at hz
    cases ht : t.store.term <;> simp only [ht,Bool.false_eq_true,↓reduceIte] at hz
    · exact simple hz (Or.inr (Or.inl rfl))
    · exact setEnd hz
  cases endCode with
  | join => apply goTau hs rfl; intro z hz; exact decEnd hz
  | decide => exact decEnd hs
  | set => exact setEnd hs
  | halt => exact simple hs (Or.inl rfl)
  | done => exact simple hs (Or.inr (Or.inl rfl))
  | empty => exact simple hs (Or.inr (Or.inr rfl))

private theorem parFinish {x : ChunkIO d} {c : LConfig (Prog x)} {ctx bs n} (cap : BranchProgress.Capacity bs n)
    (hs : c.status = .running ⟨ctx,[.code afterJoin],some bs⟩) : CanFinish c := by
  obtain ⟨z,w,path,hz⟩ := BranchProgress.canJoin (code := chunkCode d .relay) (s₀ := Store.fresh x) (out := Out) cap hs
  obtain ⟨y,tail,done⟩ := afterFinish (x := x) hz .join; exact ⟨y,path.trans tail,done⟩

/-- Existence of a local continuation to completion, even when other branches
have changed the shared store. No fairness premise is used. -/
theorem canFinish {x : ChunkIO d} (hp : IsPairing x.2) {c : LConfig (Prog x)} (hr : LReach _ c) :
    ∃ z, Relation.ReflTransGen (LStep _) c z ∧ z.status.isDone = true := by
  have forkEnd {a : LConfig (Prog x)} (state : a.status = .running ⟨freshCtx x,[.code (.par (x.2.map relayBranch) afterJoin)],none⟩) : CanFinish a := by
    apply goTau state rfl; intro z hz; exact parFinish (BranchProgress.initial _) hz
  have getEnd {a : LConfig (Prog x)} (state : a.status = .running ⟨freshCtx x,[.code makeBranches],none⟩) : CanFinish a := by
    apply goTau state rfl; intro z hz; exact forkEnd hz
  have resetEnd {a : LConfig (Prog x)} (state : a.status = .running ⟨freshCtx x,[.code (.resetCounters makeBranches)],none⟩) : CanFinish a := by
    apply goTau state rfl; intro z hz; exact getEnd hz
  have startEnd {a : LConfig (Prog x)} (state : a.status = .running (Prog x).init) : CanFinish a := by
    apply goTau state rfl; intro z hz; exact resetEnd hz
  cases invariant hp hr with
  | asleep hs _ => obtain ⟨y,path,done⟩ := startEnd (a := {c with status := .running (Prog x).init}) rfl; exact ⟨y,path.head (.wake _ hs),done⟩
  | start hs _ => exact startEnd hs
  | reset hs _ => exact resetEnd hs
  | get hs _ => exact getEnd hs
  | fork hs _ => exact forkEnd hs
  | par ctx bs hs _ fuel => obtain ⟨_,cap⟩ := fuel; exact parFinish cap hs
  | after ctx stk hs code _ => exact afterFinish hs code
  | completed o hs _ => exact ⟨c,.refl,by simp [hs,Status.isDone]⟩

theorem terminatedSpent {x : ChunkIO d} (hp : IsPairing x.2) {c : LConfig (Prog x)} (hr : LReach _ c) (i : Fin d)
    (ht : PortTerminated _ c i) : c.sent i + c.consumed i = 4 := by
  obtain ⟨z,path,done⟩ := canFinish hp hr
  have final := (completed hp (hr.trans path) done).2 i
  suffices z.sent i + z.consumed i = c.sent i + c.consumed i by omega
  clear done final; induction path with
  | refl => rfl
  | tail before step ih =>
    cases step with
    | wake | deliver => exact ih
    | op _ op => rcases localOpCount op i with eq|⟨_,touch⟩; exact eq.trans ih; exact (ht _ before _ op touch).elim

def ceiling (as : Pairs d) (p : Fin d) := 4*((as.flatMap fun a => [a.1,a.2]).count p)
private theorem ceilingCons (a : Fin d × Fin d) (as : Pairs d) (p : Fin d) : ceiling (a::as) p = due a p + ceiling as p := by
  by_cases hi : p=a.1 <;> by_cases hj : p=a.2 <;> simp_all [ceiling,due,List.count_cons,eq_comm] <;> omega

private theorem usedLe {as : Pairs d} {bs u n} (book : Book as bs u n) (p : Fin d) : u p ≤ ceiling as p := by
  induction book with
  | nil => simp [ceiling]
  | cons cell _ ih => have := cell.safe _ .stop p; rw [ceilingCons]; dsimp only at *; omega

theorem reserve {as : Pairs d} {bs u n} {j : ℕ} {st : Stk d} (book : Book as bs u n) (sel : bs[j]? = some st)
    (p : Fin d) (req : Demand st (unit p)) : u p < ceiling as p := by
  induction book generalizing j with
  | nil => simp at sel
  | @cons a as s bs v w m n ok tail ih =>
    rw [ceilingCons]; change v p + w p < _
    cases j with
    | zero => simp at sel; subst s; have h := ok.safe _ req p; simp [unit] at h; have := usedLe tail p; omega
    | succ j => have h := ih sel; have hu := ok.safe _ .stop p; change v p + 0 ≤ due a p at hu; omega

private theorem parTouch {x : ChunkIO d} (hp : IsPairing x.2) {c : LConfig (Prog x)} {ctx main bs}
    (hs : c.status = .running ⟨ctx,main,some bs⟩) (book : Glob x.2 bs c) {p} (touch : c.Touches p) : c.sent p + c.consumed p < 4 := by
  let st : (Prog x).State := ⟨ctx,main,some bs⟩; change c.status = .running st at hs
  have ins : Dispatch ctx main bs Out ((Prog x).step st) := dispatch ..
  simp only [LConfig.Touches,hs] at touch
  generalize hi : (Prog x).step st = instr at ins touch
  have cap : ceiling x.2 p = 4 := by rw [ceiling,hp.count_eq p,List.count_finRange]
  rw [← cap]; cases ins with
  | join | halt | tau => exact touch.elim
  | send j q w s pick => obtain rfl : q = p := touch; obtain ⟨_,sel,h⟩ := pick; apply reserve book sel
                         simpa using Demand.send h (.stop : Demand s (fun _ => 0))
  | test gs sc guards _ => obtain ⟨g,mem,hp'⟩ := touch; obtain ⟨_,_,_,sel,h⟩ := guards g mem; exact reserve book sel p (.inspect h hp')

theorem localCond2 (x : ChunkIO d) (hp : IsPairing x.2) : LocalCond2 (Prog x) 4 := by
  intro c hr p; refine ⟨terminatedSpent hp hr p,?_⟩; intro full z path y opY touch
  have bound : z.sent p + z.consumed p < 4 := by
    cases invariant hp (hr.trans path) with
    | par ctx bs hs book _ => exact parTouch hp hs book touch
    | asleep hs _ | completed _ hs _ => simp [LConfig.Touches,hs] at touch
    | start hs _ | reset hs _ | get hs _ | fork hs _ => rw [LConfig.Touches,hs] at touch; exact touch.elim
    | after ctx stk hs after _ => rw [LConfig.Touches,hs] at touch; cases after <;> exact touch.elim
  have mono : c.sent p + c.consumed p ≤ z.sent p + z.consumed p := by
    clear touch bound opY; induction path with
    | refl => rfl
    | tail _ st ih => cases st with
      | wake | deliver => exact ih
      | op _ op => rcases localOpCount op p with eq|⟨eq,_⟩ <;> omega
  omega

theorem bookWell {as : Pairs d} {bs u n} (book : Book as bs u n) {j : ℕ} {s : Stk d}
    (sel : bs[j]? = some s) : RelayPeek.Well s := by
  induction book generalizing j with
  | nil => simp at sel
  | cons ok _ ih => cases j with
    | zero => simp at sel; subst s; exact ok.well
    | succ j => exact ih sel

private theorem parDrain {x : ChunkIO d} {c z : LConfig (Prog x)} {ctx bs N} (cap : BranchProgress.Capacity bs N)
    (hs : c.status = .running ⟨ctx,[.code afterJoin],some bs⟩) (book : Glob x.2 bs c) (op : c.opStep = some z)
    (i : Fin d) (fresh : c.obs i < z.obs i) : ObservationDrain.Payable z i (z.obs i) := by
  let main : Stk d := [.code afterJoin]
  let st : (Prog x).State := ⟨ctx,main,some bs⟩; change c.status = .running st at hs
  have adv := BranchProgress.advance (code := chunkCode d .relay) (s₀ := Store.fresh x) (out := Out) cap hs op
  have ins : Dispatch ctx main bs Out ((Prog x).step st) := dispatch ..
  simp only [LConfig.opStep,hs] at op; generalize hi : (Prog x).step st = instr at ins op
  cases ins with
  | join | tau | send | halt => cases Option.some.inj op; exact (Nat.lt_irrefl _ fresh).elim
  | test gs sc _ win =>
    cases hf : fireFrom c.queue gs 0 with
    | none => simp [hf] at op
    | some triple =>
      obtain ⟨n,g,p⟩ := triple; obtain ⟨mem,j,f,pick,st'⟩ := win _ _ _ _ hf
      have need := (BranchProgress.guardInfo cap pick).1; obtain ⟨s,sel,h⟩ := pick
      have eqMax : max g.need 1 = 1 := max_eq_right need
      cases ht : g.take with
      | true =>
        simp [hf,ht,st'] at op; subst z; refine ⟨_,.refl,?_⟩
        by_cases he : i=p <;> simp_all [Function.update] <;> omega
      | false =>
        simp [hf,ht,st'] at op; subst z
        by_cases he : i=p
        · subst i; obtain ⟨peek,_,_,_⟩ := bookWell book sel
          obtain ⟨m,claim⟩ := peek _ _ _ h c.queue p (ObservationDrain.selected hf) ht
          have pend : ObservationDrain.Pending (bs.set j (f p).2) c.queue p := ⟨j,_,m,by simp [List.getElem?_eq_some_iff.mp sel |>.choose],claim⟩
          rcases adv with join|⟨M,_,w,b,e,cm⟩
          · cases join
          · cases e
            dsimp only at fresh ⊢; simp only [Function.update_self,eqMax] at fresh ⊢
            rw [max_eq_right (by omega : c.obs p ≤ c.consumed p+1)]
            apply ObservationDrain.payPending (code := chunkCode d .relay) (s₀ := Store.fresh x) (out := Out) cm _ rfl
            exact pend
        · simp [Function.update,he] at fresh

theorem localCond3 (x : ChunkIO d) (hp : IsPairing x.2) : LocalCond3 (Prog x) := by
  apply ObservationDrain.ofNew; intro c z hr op i fresh
  cases invariant hp hr with
  | par ctx bs hs book fuel => obtain ⟨_,cap⟩ := fuel; exact parDrain cap hs book op i fresh
  | asleep hs _ | completed _ hs _ => simp [LConfig.opStep,hs] at op
  | start hs _ | reset hs _ | get hs _ | fork hs _ =>
    rw [LConfig.opStep,hs] at op; change some _ = some z at op; cases Option.some.inj op; exact (Nat.lt_irrefl _ fresh).elim
  | after ctx stk hs code _ => cases code <;> rw [LConfig.opStep,hs] at op <;> change some _ = some z at op <;> cases Option.some.inj op <;> exact (Nat.lt_irrefl _ fresh).elim

theorem conditions (x : ChunkIO d) (hp : IsPairing x.2) : LocalCond1 (Prog x) ∧ LocalCond2 (Prog x) 4 ∧ LocalCond3 (Prog x) :=
  ⟨localCond1 x hp,localCond2 x hp,localCond3 x hp⟩

end EulerianLE.RelayLedger

namespace EulerianLE.CheckParallel
open ChunkORBudget RelayLedger ChunkParallel BranchProgress LocalCertificate
variable {d : ℕ} {O : Type} {code : Code d (Store d)} {s₀ : Store d} {out : Ctx d (Store d) → O}

private def Account (M : Pairs d) (bs : List (Stack d (Store d))) (σ ρ : Counts d) := Book M bs (fun p => σ p+ρ p) (∑ p, σ p)

private theorem finish {M : Pairs d} {bs σ ρ} (hp : IsPairing M) (book : Account M bs σ ρ) (empty : ∀ st ∈ bs, st = []) :
    (∑ p, σ p = ∑ p, ρ p) ∧ ∀ p, σ p + ρ p = 4 := by
  obtain ⟨s,u⟩ := whole book empty
  have all4 (p : Fin d) : σ p + ρ p = 4 := by simpa [hp.count_eq p] using u p
  have len (as : Pairs d) : (CheckProbe.ends as).length = 2*as.length := by induction as with | nil => rfl | cons a as ih => change (CheckProbe.ends as).length+2 = _; simp [ih]; omega
  have hd := hp.length_eq; change (CheckProbe.ends M).length = _ at hd; rw [len,List.length_finRange] at hd
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl fun p _ => all4 p; simp [Finset.sum_add_distrib] at total; exact ⟨by omega,all4⟩

private theorem tauBook {M : Pairs d} {bs σ ρ ctx j w t} (book : Account M bs σ ρ) (pick : Pick ctx bs j (.tau w t)) : Account M (bs.set j t) σ ρ := by
  obtain ⟨st,sel,e⟩ := pick
  have h := updateBook book sel (st' := t) (fun _ => 0) 0 (fun a v m ok => ⟨fun _ _ ex => by simpa using ok.exactPay _ _ (.tau e ex),fun _ ex p => by simpa using ok.safe _ (.tau e ex) p,by obtain ⟨_,ht,_,_⟩ := ok.well; exact ht _ _ _ e⟩)
  simpa [Account] using h

private theorem sendBook {M : Pairs d} {bs σ ρ ctx j i w t} (book : Account M bs σ ρ) (pick : Pick ctx bs j (.send i w t)) : Account M (bs.set j t) (inc σ i) ρ := by
  obtain ⟨st,sel,e⟩ := pick
  have h := updateBook book sel (st' := t) (unit i) 1 (fun a v m ok => by
    constructor
    · intro b n ex; obtain ⟨hp,hn⟩ := ok.exactPay _ _ (.send e ex); exact ⟨fun p => by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hp p,by omega⟩
    · intro b ex p; simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ok.safe _ (.send e ex) p
    · obtain ⟨_,_,kt,_⟩ := ok.well; exact kt _ _ _ _ e)
  unfold Account; convert h using 1
  · funext p; by_cases eq : p=i <;> simp [inc,unit,Function.update,eq] <;> omega
  · change (∑ p, Function.update σ i (σ i+1) p) = _; rw [Finset.sum_update_of_mem (Finset.mem_univ i),← Finset.sum_erase_add _ σ (Finset.mem_univ i),Finset.sdiff_singleton_eq_erase]; omega

private theorem testBook {M : Pairs d} {bs σ ρ ctx j g f p} (book : Account M bs σ ρ) (pick : Pick ctx bs j (.block g f)) (mem : p ∈ g.ports) :
    Account M (bs.set j (f p).2) σ (nextCount g ρ p) := by
  obtain ⟨st,sel,e⟩ := pick; let chg := fun q => if g.take then unit p q else 0
  have h := updateBook book sel (st' := (f p).2) chg 0 (fun a v m ok => by
    constructor
    · intro b n ex; obtain ⟨hp,hn⟩ := ok.exactPay _ _ (.test e mem ex); exact ⟨fun q => by simpa [chg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hp q,by omega⟩
    · intro b ex q; simpa [chg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ok.safe _ (.test e mem ex) q
    · obtain ⟨_,_,_,kt⟩ := ok.well; exact kt _ _ _ e p mem)
  unfold Account; simp only [Nat.add_zero] at h; convert h using 1; funext q; cases ht : g.take <;> by_cases eq : q=p <;> simp [chg,nextCount,inc,unit,ht,Function.update,eq] <;> omega

theorem certify {M : Pairs d} (hp : IsPairing M) {ctx main bs σ ρ N} (book : Account M bs σ ρ) (cap : Capacity bs N)
    (after : ∀ w s r, (∑ p, s p = ∑ p, r p) → (∀ p, s p+r p=4) → Tree (code.prog s₀ out) 4 ⟨w,main,none⟩ s r) :
    Tree (code.prog s₀ out) 4 ⟨ctx,main,some bs⟩ σ ρ := by
  let st : (code.prog s₀ out).State := ⟨ctx,main,some bs⟩
  have ins : Dispatch ctx main bs out ((code.prog s₀ out).step st) := dispatch ..
  generalize hi : (code.prog s₀ out).step st = instr at ins
  have ceiling4 p : ceiling M p = 4 := by rw [ceiling,hp.count_eq p,List.count_finRange]
  cases ins with
  | join empty => obtain ⟨balanced,full⟩ := finish hp book empty; exact .tau hi (after _ _ _ balanced full)
  | halt _ bad => exact (noAbort book bad).elim
  | tau j w t pick => obtain ⟨m,lt,cap'⟩ := tauLess cap pick; exact .tau hi (certify hp (tauBook book pick) cap' after)
  | send j i w t pick =>
    obtain ⟨m,lt,cap'⟩ := sendLess cap pick; apply Tree.send hi _ (certify hp (sendBook book pick) cap' after)
    obtain ⟨s,sel,h⟩ := pick; rw [←ceiling4 i]; exact reserve book sel i (by simpa using Demand.send h (.stop : Demand t (fun _ => 0)))
  | test gs sc guards win =>
    apply Tree.test hi
    · obtain ⟨g,mem,j,f,pick⟩ := waiting ctx main bs out hi; exact ⟨g,mem,(guardInfo cap pick).2⟩
    · intro g mem p hp'; obtain ⟨j,f,s,sel,h⟩ := guards g mem; rw [←ceiling4 p]; exact reserve book sel p (.inspect h hp')
    · intro Q n g p hf; obtain ⟨mem,j,f,pick,e⟩ := win _ _ _ _ hf; obtain ⟨m,lt,cap'⟩ := testLess cap pick mem
      rw [e]; exact certify hp (testBook book pick mem) cap' after
    · intro Q n g p hf z status que; obtain ⟨mem,j,f,pick,e⟩ := win _ _ _ _ hf; obtain ⟨m,_,cap'⟩ := testLess cap pick mem
      have one := max_eq_right (guardInfo cap pick).1; obtain ⟨s,sel,h⟩ := pick
      cases ht : g.take with
      | true => exact ⟨z,.refl,by simp [one,ht]⟩
      | false =>
        obtain ⟨wk,_,_,_⟩ := bookWell book sel; obtain ⟨n,claim⟩ := wk _ _ _ h Q p (ObservationDrain.selected hf) ht
        rw [e] at status; simp only [nextQueue,ht,Bool.false_eq_true,↓reduceIte] at que
        simp only [one,ht,Bool.false_eq_true,↓reduceIte,Nat.sub_zero]
        apply ObservationDrain.payPending cap' _ status; rw [que]; exact ⟨j,_,n,by simp [List.getElem?_eq_some_iff.mp sel |>.choose],claim⟩
termination_by N

def branch (a : Fin d × Fin d) (role : ORRole) : Code d (Store d) := .orCall role a.1 a.2 fun o => .set (setOut a o) .done

private theorem branchReady (a : Fin d × Fin d) (role : ORRole) : Bounded 9 [.code (branch a role)] ∧ RelayPeek.Well [.code (branch a role)] := by
  constructor
  · intro ctx; have t := orBound a.1 a.2 (fun o => .set (setOut a o) .done) [] 2 (by intro o c v w; rfl) role.start
    cases role <;> exact t
  · apply RelayPeek.make; intro _; apply RelayPeek.orWell; intro o; apply RelayPeek.make; intro _; apply RelayPeek.make; intro _; apply RelayPeek.make; intro _; trivial

private theorem startCell (a : Fin d × Fin d) (ne : a.1 ≠ a.2) (role : ORRole) :
    Cell a [.code (branch a role)] (RelayBranchBudget.bump a.1 a.2 2) 2 := by
  refine ⟨?_,?_,(branchReady _ _).2⟩
  · intro rem n ex; obtain ⟨rfl,rfl⟩ := RelayBranchBudget.callRole a a.1 a.2 ne role _ _ ex
    exact ⟨fun p => by by_cases i : p=a.1 <;> by_cases j : p=a.2 <;> simp_all [RelayBranchBudget.bump,unit,due,eq_comm],rfl⟩
  · intro rem ex p; have cap := RelayBranchBudget.coverRole a a.1 a.2 ne role _ ex p
    by_cases i : p=a.1 <;> by_cases j : p=a.2 <;> simp_all [RelayBranchBudget.bump,unit,due,eq_comm] <;> omega

private theorem initial (M : Pairs d) (dis : ∀ a ∈ M, a.1 ≠ a.2) (roles : Fin d × Fin d → ORRole) :
    let bs := (M.map fun a => branch a (roles a)).map fun k => [.code k]
    Book M bs (fun p => 2*((CheckProbe.ends M).count p)) (2*M.length) ∧ Capacity bs (9*M.length) := by
  induction M with
  | nil => exact ⟨Book.nil,Capacity.nil⟩
  | cons a M ih =>
    obtain ⟨tail,cap⟩ := ih fun v hv => dis v (List.mem_cons_of_mem _ hv)
    dsimp only; constructor
    · convert Book.cons (startCell a (dis a List.mem_cons_self) (roles a)) tail using 1
      · rfl
      · funext p; by_cases i : p=a.1 <;> by_cases j : p=a.2 <;> simp_all [CheckProbe.ends,RelayBranchBudget.bump,unit,eq_comm] <;> omega
      · simp; omega
    · simpa [Nat.mul_add,Nat.add_comm] using Capacity.cons (branchReady a (roles a)).1 cap

/-- The local-leader path starts global OR with two operations already spent
at every port and balanced total traffic. The inherited *total* number of
sends is two per input pair; no such per-pair claim is needed. -/
theorem globalTree {ctx : Ctx d (Store d)} {k rest} (hp : IsPairing ctx.store.pi)
    (used : ∀ p, ctx.sig p + ctx.rho p = 2) (bal : ∑ p, ctx.sig p = ∑ p, ctx.rho p)
    (after : ∀ w s r, (∑ p, s p = ∑ p, r p) → (∀ p, s p+r p=4) → Tree (code.prog s₀ out) 4 ⟨w,.code (.set (fun t => {t with cgl := allZero t}) k)::rest,none⟩ s r) :
    Tree (code.prog s₀ out) 4 ⟨ctx,.code (cglB k)::rest,none⟩ ctx.sig ctx.rho := by
  let M := ctx.store.pi
  let roles := fun (a : Fin d × Fin d) => if some a.2 = (lexMin M).map (·.2) then ORRole.initiator else ORRole.participant false
  have dis : ∀ a ∈ M, a.1 ≠ a.2 := by
    have nd := hp.nodup_iff.mpr (List.nodup_finRange d); intro a ha; have := List.nodup_flatMap.mp nd |>.1 a ha; simpa using this
  obtain ⟨book,cap⟩ := initial M dis roles
  have len (as : Pairs d) : (CheckProbe.ends as).length = 2*as.length := by induction as with | nil => rfl | cons a as ih => change (CheckProbe.ends as).length+2 = _; simp [ih]; omega
  have hd := hp.length_eq; change (CheckProbe.ends M).length = _ at hd; rw [len,List.length_finRange] at hd
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl fun p _ => used p; simp [Finset.sum_add_distrib] at total
  apply Tree.tau rfl; apply Tree.tau rfl; apply certify hp _ cap after
  unfold Account; convert book using 1
  · funext p; change ctx.sig p + ctx.rho p = 2*((ctx.store.pi.flatMap fun a => [a.1,a.2]).count p); rw [used,hp.count_eq p,List.count_finRange]
  · omega

end EulerianLE.CheckParallel

namespace EulerianLE.CheckChunk
open CheckInstructions LocalCertificate CheckProbe
variable {d : ℕ} {O : Type} {code : Code d (Store d)} {s₀ : Store d} {out : Ctx d (Store d) → O}

private theorem recvFold (xs : List (Fin d)) {k rest} {c : Ctx d (Store d)} (full : ∀ p, c.sig p = 2) (bound : ∀ p, c.rho p ≤ 2)
    (outside : ∀ p ∉ xs, c.rho p = 2) (after : ∀ w : Ctx d (Store d), w.store = c.store → (∀ p, w.sig p=2) → (∀ p, w.rho p=2) → At code s₀ out w (.code k::rest)) :
    At code s₀ out c (.code (xs.foldr (fun i k' => .get fun w => .recv i (2-w.rho i) k') k)::rest) := by
  induction xs generalizing c with
  | nil => exact after c rfl full (fun p => outside p (by simp))
  | cons i xs ih =>
    apply Tree.tau rfl; apply recvTree (ctx := c) i (2-c.rho i) (by have := bound i; rw [full]; omega)
    apply ih (c := {c with rho := addN c.rho i (2-c.rho i)}) full
    · intro p; by_cases e : p=i <;> simp [addN,Function.update,e,bound] <;> omega
    · intro p h; by_cases e : p=i
      · subst p; simp [addN]; have := bound i; omega
      · simp [addN,Function.update,e,outside p (by simp [e,h])]
    · exact after

private theorem sendFold (xs : List (Fin d)) {k rest} {c : Ctx d (Store d)} (bound : ∀ p, c.sig p ≤ 2 ∧ c.rho p ≤ 2)
    (outside : ∀ p ∉ xs, c.sig p = 2) (after : ∀ w : Ctx d (Store d), w.store = c.store → (∀ p, w.sig p=2) → w.rho=c.rho → At code s₀ out w (.code k::rest)) :
    At code s₀ out c (.code (xs.foldr (fun i k' => .get fun w => sendN i (2-w.sig i) k') k)::rest) := by
  induction xs generalizing c with
  | nil => exact after c rfl (fun p => outside p (by simp)) rfl
  | cons i xs ih =>
    apply Tree.tau rfl; apply sendTree (ctx := c) i (2-c.sig i) (by obtain ⟨a,b⟩ := bound i; omega)
    apply ih
    · intro p; have h := bound p; by_cases e : p=i
      · subst p; simp [addN]; omega
      · simpa [addN,Function.update,e] using h
    · intro p h; by_cases e : p=i
      · subst p; simp [addN]; have := (bound i).1; omega
      · simp [addN,Function.update,e,outside p (by simp [e,h])]
    · exact after

private theorem rebalanced {k rest} {c : Ctx d (Store d)} (bound : ∀ p, c.sig p ≤ 2 ∧ c.rho p ≤ 2)
    (after : ∀ w : Ctx d (Store d), w.store=c.store → (∀ p, w.sig p=2) → (∀ p, w.rho p=2) → At code s₀ out w (.code k::rest)) :
    At code s₀ out c (.code (rebalanceB k)::rest) := by
  apply sendFold _ bound (by simp); intro w hw sig rho
  apply recvFold _ sig (fun p => rho ▸ (bound p).2) (by simp); intro z hz; exact after z (hz.trans hw)

private theorem mergeLoop {s t} (walk : CheckMerge.MergesTo (d := d) s t) {σ ρ} {k rest}
    (after : At code s₀ out ⟨t,σ,ρ⟩ (.code k::rest)) :
    At code s₀ out ⟨s,σ,ρ⟩ (.code (.loop (fun c => twoCycles c.store) (.set mergeStep .done) k)::rest) := by
  induction walk with
  | done off => apply Tree.tau _ after; simp [Code.prog,RunState.step,bstep,off]
  | pass on _ ih => apply Tree.tau (by simp [Code.prog,RunState.step,bstep,on]; rfl); apply Tree.tau rfl; apply Tree.tau rfl; exact ih after

private abbrev Prog (x : ChunkIO d) := chunkProg d .check x
private def Out (c : Ctx d (Store d)) := (c.store.result,c.store.pi)
private abbrev Typ (x : ChunkIO d) := At (chunkCode d .check) (Store.fresh x) Out
private def ending : Code d (Store d) := .get fun c => if c.store.cgl then .set (fun s => {s with result := .leader}) .halt else .done
private def runGlobal : Code d (Store d) := .get fun c => if c.store.cll then cglB ending else .done
private def setLocal : Code d (Store d) := .set (fun s => {s with cll := !anyCounting s}) runGlobal
private def splitLocal : Code d (Store d) := .get fun c => if anyCounting c.store then rebalanceB (.set finalSplice setLocal) else setLocal

private theorem afterGlobal (x : ChunkIO d) (w : Ctx d (Store d)) (s r : Counts d) (bal : ∑ p, s p = ∑ p, r p) (used : ∀ p, s p+r p=4) :
    Tree (Prog x) 4 ⟨w,[.code (.set (fun t => {t with cgl := allZero t}) ending)],none⟩ s r := by
  apply Tree.tau rfl; apply Tree.tau rfl
  cases h : allZero w.store <;> simp only [h,Bool.false_eq_true,↓reduceIte]
  · apply Tree.tau rfl; exact Tree.done rfl bal used
  · apply Tree.tau rfl; exact Tree.done rfl bal used

private theorem splitTree {x : ChunkIO d} {c : Ctx d (Store d)} (hp : IsPairing c.store.pi)
    (ledger : Ledger c.store c.sig c.rho) (stop : firstUnclassified c.store = none) : Typ x c [.code splitLocal] := by
  apply Tree.tau rfl
  cases h : anyCounting c.store with
  | false =>
    change Typ x c [.code (if anyCounting c.store then _ else _)]
    simp only [h,Bool.false_eq_true,↓reduceIte]; apply Tree.tau rfl; apply Tree.tau rfl
    simp only [h,Bool.not_false,↓reduceIte]; apply CheckParallel.globalTree (ctx := {c with store := {c.store with cll := true}}) hp (twoUsed ledger stop h) ledger.balanced
    exact afterGlobal x
  | true =>
    change Typ x c [.code (if anyCounting c.store then _ else _)]; simp only [h,↓reduceIte]
    apply rebalanced (atMostTwo ledger); intro w same sent consumed
    have preserve (s : Store d) : (finalSplice s).pcls = s.pcls := by
      unfold finalSplice; cases gammaCycles s.pi s.W with
      | nil => rfl
      | cons v vs => dsimp only; cases firstPairWith s.pi (fun i => decide (i ∈ v)) <;> cases firstPairWith s.pi (fun i => decide (i ∉ v)) <;> rfl
    have old : anyCounting (finalSplice w.store) = true := by simpa [anyCounting,preserve,same] using h
    apply Tree.tau rfl; apply Tree.tau rfl; apply Tree.tau rfl
    simp only [old,Bool.not_true,Bool.false_eq_true,↓reduceIte]; apply Tree.tau rfl; apply Tree.done rfl
    · simp [sent,consumed]
    · intro p; simp [sent,consumed]

private theorem checkTree (x : ChunkIO d) (hp : IsPairing x.2) : Tree (Prog x) 4 (Prog x).init (fun _ => 0) (fun _ => 0) := by
  apply Tree.tau rfl; apply Tree.tau rfl; apply Tree.tau rfl
  apply CheckProbeLoop.certify (ledger := initial x)
  intro w same ledger ended; apply Tree.tau rfl; apply Tree.tau rfl
  let p := {w.store with probeDone := true}; let s := orientAll p
  have pair : IsPairing s.pi := CheckOrient.orientAllPairing p (same ▸ hp) ledger.disjoint
  obtain ⟨t,walk,_,pair',keep⟩ := CheckMerge.exits s pair ledger.disjoint
  apply mergeLoop (s := s) walk
  apply splitTree pair'
  · rw [keep]; exact ⟨ledger.balanced,ledger.disjoint,ledger.classified,ledger.sent,ledger.consumed⟩
  · rw [keep]; exact ended

/-- Check satisfies all three local conditions for every input pairing and
arbitrary local deliveries (including no arrivals while discharging a peek). -/
theorem conditions (x : ChunkIO d) (hp : IsPairing x.2) : LocalCond1 (chunkProg d .check x) ∧ LocalCond2 (chunkProg d .check x) 4 ∧ LocalCond3 (chunkProg d .check x) :=
  LocalCertificate.conditions (checkTree x hp)

end EulerianLE.CheckChunk

open EulerianLE

theorem solution (r : ℕ) (hr : 1 ≤ r) (id deg : ℕ) (x : ChunkIO deg) (hx : IsPairing x.2) :
    LocalCond1 (chunkProg deg (chunkKind r id) x) ∧
    LocalCond2 (chunkProg deg (chunkKind r id) x) 4 ∧
    LocalCond3 (chunkProg deg (chunkKind r id) x) := by
  unfold chunkKind; simp only [show r ≠ 0 by omega,↓reduceIte]
  split
  · exact CountingChunk.conditions x
  · split
    · exact CheckChunk.conditions x hx
    · exact RelayLedger.conditions x hx
