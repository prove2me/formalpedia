-- Prove2me | solution 1 for InterviewSched.corollary_17_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:42:51.315578+00:00
-- url     : https://prove2.me/submissions/48418069-4fd0-437a-b59f-8b4324c8833f

import Mathlib
import Definitions.hex_1b.hex_cc.Def_InterviewSched_Algorithm2
import Definitions.hex_cd.hex_9f.Def_InterviewSched_AdaptivePolicy
section IS_Basic
set_option autoImplicit false
open Classical MeasureTheory
open scoped ENNReal
namespace InterviewSched
variable {n m : ℕ}
instance : Countable Act := by
  have : Function.Injective (fun a : Act => match a with
    | Act.interview => (0 : ℕ) | Act.rejectNoInterview => 1
    | Act.proposalRejected => 2 | Act.proposalAccepted => 3) := by
    intro a b h; cases a <;> cases b <;> simp_all
  exact this.countable
instance : Countable (StepInfo n m) := by
  have : Function.Injective (fun e : StepInfo n m => (e.app, e.pos, e.act)) := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h; simp_all
  exact this.countable
instance : Countable (State n m) := by
  have : Function.Injective (fun s : State n m => (s.μ, s.Z, s.rej)) := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h; simp_all
  exact this.countable
instance : Countable (Entry n m) := by
  have : Function.Injective (fun e : Entry n m => (e.info, e.before, e.after, e.phase, e.iter)) := by
    rintro ⟨a, b, c, d, e⟩ ⟨a', b', c', d', e'⟩ h; simp_all
  exact this.countable
instance : Countable (Phase1Iter n m) := by
  have : Function.Injective (fun e : Phase1Iter n m => (e.start, e.pending, e.M)) := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h; simp_all
  exact this.countable
instance : Countable (Phase1Result n m) := by
  have : Function.Injective (fun e : Phase1Result n m => (e.log, e.iters, e.final, e.fellBack)) := by
    rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h; simp_all
  exact this.countable
instance : Countable (Alg2Run n m) := by
  have : Function.Injective (fun e : Alg2Run n m =>
      (e.log, e.phase1, e.final, e.phase1Rounds, e.phase2Rounds, e.phase3Rounds)) := by
    rintro ⟨a, b, c, d, e, f⟩ ⟨a', b', c', d', e', f'⟩ h; simp_all
  exact this.countable
instance : MeasurableSpace (State n m) := ⊤
instance : DiscreteMeasurableSpace (State n m) := ⟨fun _ => trivial⟩
instance : MeasurableSpace (Alg2Run n m) := ⊤
instance : DiscreteMeasurableSpace (Alg2Run n m) := ⟨fun _ => trivial⟩
def NoTie (I : Instance n m) (ω : ValueTable n m) : Prop :=
  ∀ i j, ω.1 i j ≠ I.V i j ∧ ω.2 j i ≠ I.U j i
def HasLike (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m) (i : Fin n) : Prop :=
  ∃ j, LikesApp I ω Z i j
structure Inv (I : Instance n m) (ω : ValueTable n m) (s : State n m) : Prop where
  matching : IsMatching s.μ
  matchedZ : ∀ i j, s.μ i = some j → (i, j) ∈ s.Z
  matchedNotRej : ∀ i j, s.μ i = some j → (i, j) ∉ s.rej
  rejValid : ∀ i j, (i, j) ∈ s.rej → ((uZ I ω s.Z j i : ℝ) : WithBot ℝ) ≤ posVal I ω s.Z s.μ j
  top : ∀ i j, s.μ i = some j → ∀ j', (i, j') ∉ s.rej → vZ I ω s.Z i j' ≤ vZ I ω s.Z i j
def ListsOK (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m) (L : PrefLists n m) :
    Prop :=
  (∀ p ∈ L, p ∈ Z) ∧ ∀ i j j', (i, j) ∈ L → (i, j') ∉ L → vZ I ω Z i j' ≤ vZ I ω Z i j
def pot (s : State n m) : ℕ := s.Z.card + s.rej.card + (m - unmatchedPositions s.μ)
noncomputable def unhappyPositions (I : Instance n m) (ω : ValueTable n m) (s : State n m) : ℕ :=
  (Finset.univ.filter fun j : Fin m =>
    ¬ ∃ i, partner s.μ j = some i ∧ LikesPos I ω s.Z j i).card
noncomputable def likedCells (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m) :
    Finset (Fin n × Fin m) :=
  Z.filter fun p => I.V p.1 p.2 < ω.1 p.1 p.2
noncomputable def ldCells (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m) :
    Finset (Fin n × Fin m) :=
  Z.filter fun p => I.V p.1 p.2 < ω.1 p.1 p.2 ∧ ¬ I.U p.2 p.1 < ω.2 p.2 p.1
def AppHappyAt (I : Instance n m) (ω : ValueTable n m) (tr : ℕ → State n m) (k : ℕ) (i : Fin n) :
    Prop :=
  ∀ t, appCount (tr t).Z i = k → ∃ j, LikesApp I ω (tr t).Z i j
def AppMutualHappyAt (I : Instance n m) (ω : ValueTable n m) (tr : ℕ → State n m) (k : ℕ)
    (i : Fin n) : Prop :=
  ∀ t, appCount (tr t).Z i = k → ∃ j, LikeEachOther I ω (tr t).Z i j
def PosMutualHappyAt (I : Instance n m) (ω : ValueTable n m) (tr : ℕ → State n m) (k : ℕ)
    (j : Fin m) : Prop :=
  ∀ t, posCount (tr t).Z j = k → ∃ i, LikeEachOther I ω (tr t).Z i j
structure P2Start (I : Instance n m) (ω : ValueTable n m) (s0 : State n m) (k : ℕ) : Prop where
  inv : Inv I ω s0
  rej_empty : s0.rej = ∅
  like_iff : ∀ i j, (i, j) ∈ s0.Z → (I.V i j < ω.1 i j ↔ s0.μ i = some j)
  unmatched_fresh : ∀ i, s0.μ i = none → ∀ j, (i, j) ∉ s0.Z
  unmatched_pos : unmatchedPositions s0.μ + 1 ≤ k
  app_le : ∀ i, appCount s0.Z i ≤ k
  pos_le : ∀ j, posCount s0.Z j ≤ k
namespace Basic
theorem find_finRange {N : ℕ} (p : Fin N → Bool) (i : Fin N) :
    (List.finRange N).find? p = some i ↔ p i = true ∧ ∀ i' < i, p i' = false := by
  rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hp, k, hk, hki, hall⟩
    simp only [List.getElem_finRange] at hki
    subst hki
    refine ⟨hp, fun i' hi' => ?_⟩
    have hk2 : i'.val < k := by simpa [Fin.lt_def] using hi'
    have := hall i'.val hk2
    simpa [List.getElem_finRange] using this
  · rintro ⟨hp, hall⟩
    refine ⟨hp, i.val, by simp, by simp [List.getElem_finRange], fun k hk => ?_⟩
    have := hall ⟨k, by omega⟩ (by simp [Fin.lt_def]; omega)
    simpa [List.getElem_finRange] using this
end Basic
theorem partner_eq_some_iff {μ : Matching n m} (hμ : IsMatching μ) (i : Fin n) (j : Fin m) :
    partner μ j = some i ↔ μ i = some j := by
  constructor
  · intro h; unfold partner at h; simpa using List.find?_some h
  · intro h
    cases hp : partner μ j with
    | none =>
      unfold partner at hp
      have := List.find?_eq_none.1 hp i (List.mem_finRange i)
      simp [h] at this
    | some i' =>
      unfold partner at hp
      have := List.find?_some hp
      simp only [decide_eq_true_eq] at this
      rw [hμ i' i j this h]
theorem partner_eq_none_iff (μ : Matching n m) (j : Fin m) :
    partner μ j = none ↔ ∀ i, μ i ≠ some j := by
  unfold partner; rw [List.find?_eq_none]; simp
theorem selectApplicant_eq_some_iff (s : State n m) (i : Fin n) :
    selectApplicant s = some i ↔ IsActive s i ∧ ∀ i' : Fin n, i' < i → ¬ IsActive s i' := by
  unfold selectApplicant; rw [Basic.find_finRange]; simp
theorem selectApplicant_eq_none_iff (s : State n m) :
    selectApplicant s = none ↔ ∀ i, ¬ IsActive s i := by
  unfold selectApplicant; rw [List.find?_eq_none]; simp
namespace Basic
noncomputable def pickF (I : Instance n m) (ω : ValueTable n m) (s : State n m) (i : Fin n)
    (best : Option (Fin m)) (j : Fin m) : Option (Fin m) :=
  if (i, j) ∈ s.rej then best
  else
    match best with
    | none => some j
    | some b =>
      if vZ I ω s.Z i b < vZ I ω s.Z i j ∨
          (vZ I ω s.Z i j = vZ I ω s.Z i b ∧
            posVal I ω s.Z s.μ j < posVal I ω s.Z s.μ b)
      then some j else some b
theorem pickPosition_eq_fold (I : Instance n m) (ω : ValueTable n m) (s : State n m) (i : Fin n) :
    pickPosition I ω s i = (List.finRange m).foldl (pickF I ω s i) none := rfl
def PInv (I : Instance n m) (ω : ValueTable n m) (s : State n m) (i : Fin n)
    (r : Option (Fin m)) (l : List (Fin m)) : Prop :=
  (r = none ↔ ∀ j ∈ l, (i, j) ∈ s.rej) ∧
  ∀ b, r = some b → b ∈ l ∧ (i, b) ∉ s.rej ∧ ∀ j' ∈ l, (i, j') ∉ s.rej →
    vZ I ω s.Z i j' ≤ vZ I ω s.Z i b ∧
    (vZ I ω s.Z i j' = vZ I ω s.Z i b → posVal I ω s.Z s.μ b ≤ posVal I ω s.Z s.μ j') ∧
    (j' < b → vZ I ω s.Z i j' = vZ I ω s.Z i b → posVal I ω s.Z s.μ b < posVal I ω s.Z s.μ j')
theorem pickF_step (I : Instance n m) (ω : ValueTable n m) (s : State n m) (i : Fin n)
    (l : List (Fin m)) (a : Fin m) (hla : ∀ x ∈ l, x < a) (best : Option (Fin m))
    (h : PInv I ω s i best l) : PInv I ω s i (pickF I ω s i best a) (l ++ [a]) := by
  obtain ⟨hn, hs⟩ := h
  unfold pickF
  by_cases ha : (i, a) ∈ s.rej
  · rw [if_pos ha]
    refine ⟨?_, ?_⟩
    · rw [hn]; constructor
      · intro h j hj; rcases List.mem_append.1 hj with hj | hj
        · exact h j hj
        · simp at hj; subst hj; exact ha
      · intro h j hj; exact h j (List.mem_append_left _ hj)
    · intro b hb
      obtain ⟨h1, h2, h3⟩ := hs b hb
      refine ⟨List.mem_append_left _ h1, h2, fun j' hj' hr => ?_⟩
      rcases List.mem_append.1 hj' with hj' | hj'
      · exact h3 j' hj' hr
      · simp at hj'; subst hj'; exact absurd ha hr
  · rw [if_neg ha]
    cases best with
    | none =>
      have hall := hn.1 rfl
      refine ⟨?_, ?_⟩
      · simp only [reduceCtorEq, false_iff, not_forall]
        exact ⟨a, by simp, ha⟩
      · intro b hb
        simp only [Option.some.injEq] at hb; subst hb
        refine ⟨by simp, ha, fun j' hj' hr => ?_⟩
        rcases List.mem_append.1 hj' with hj' | hj'
        · exact absurd (hall j' hj') hr
        · simp at hj'; subst hj'
          exact ⟨le_rfl, fun _ => le_rfl, fun h => absurd h (lt_irrefl _)⟩
    | some b =>
      obtain ⟨hbl, hbr, hb3⟩ := hs b rfl
      have hba : b < a := hla b hbl
      dsimp only
      split_ifs with hc
      · refine ⟨by simp [ha], ?_⟩
        intro b' hb'; simp only [Option.some.injEq] at hb'; subst hb'
        refine ⟨by simp, ha, fun j' hj' hr => ?_⟩
        rcases List.mem_append.1 hj' with hj' | hj'
        · obtain ⟨c1, c2, c3⟩ := hb3 j' hj' hr
          rcases hc with hc | ⟨hc1, hc2⟩
          · refine ⟨c1.trans hc.le, fun he => absurd (he ▸ c1) (not_le.2 hc),
              fun _ he => absurd (he ▸ c1) (not_le.2 hc)⟩
          · refine ⟨c1.trans hc1.ge, fun he => (hc2.trans_le (c2 (he.trans hc1))).le,
              fun _ he => hc2.trans_le (c2 (he.trans hc1))⟩
        · simp at hj'; subst hj'
          exact ⟨le_rfl, fun _ => le_rfl, fun h => absurd h (lt_irrefl _)⟩
      · refine ⟨by simp [ha], ?_⟩
        intro b' hb'; simp only [Option.some.injEq] at hb'; subst hb'
        refine ⟨List.mem_append_left _ hbl, hbr, fun j' hj' hr => ?_⟩
        rcases List.mem_append.1 hj' with hj' | hj'
        · exact hb3 j' hj' hr
        · simp at hj'; subst hj'
          rw [not_or, not_lt, not_and] at hc
          refine ⟨hc.1, fun he => not_lt.1 (hc.2 he), fun h => absurd h (not_lt.2 hba.le)⟩
theorem pick_all (I : Instance n m) (ω : ValueTable n m) (s : State n m) (i : Fin n)
    (l : List (Fin m)) (hp : l.Pairwise (· < ·)) :
    PInv I ω s i (l.foldl (pickF I ω s i) none) l := by
  induction l using List.reverseRecOn with
  | nil => refine ⟨by simp, fun b hb => ?_⟩; simp at hb
  | append_singleton l a ih =>
    rw [List.pairwise_append] at hp
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    exact pickF_step I ω s i l a (fun x hx => hp.2.2 x hx a (by simp)) _ (ih hp.1)
theorem pick_inv (I : Instance n m) (ω : ValueTable n m) (s : State n m) (i : Fin n) :
    PInv I ω s i (pickPosition I ω s i) (List.finRange m) := by
  rw [pickPosition_eq_fold]; exact pick_all I ω s i _ (List.pairwise_lt_finRange m)
end Basic
theorem pickPosition_spec (I : Instance n m) (ω : ValueTable n m) (s : State n m) (i : Fin n)
    (j : Fin m) (h : pickPosition I ω s i = some j) :
    (i, j) ∉ s.rej ∧
    (∀ j', (i, j') ∉ s.rej → vZ I ω s.Z i j' ≤ vZ I ω s.Z i j) ∧
    (∀ j', (i, j') ∉ s.rej → vZ I ω s.Z i j' = vZ I ω s.Z i j →
      posVal I ω s.Z s.μ j ≤ posVal I ω s.Z s.μ j') ∧
    (∀ j', j' < j → (i, j') ∉ s.rej → vZ I ω s.Z i j' = vZ I ω s.Z i j →
      posVal I ω s.Z s.μ j < posVal I ω s.Z s.μ j') := by
  obtain ⟨_, h1, h2⟩ := (Basic.pick_inv I ω s i).2 j h
  exact ⟨h1, fun j' hr => (h2 j' (List.mem_finRange _) hr).1,
    fun j' hr => (h2 j' (List.mem_finRange _) hr).2.1,
    fun j' hlt hr => (h2 j' (List.mem_finRange _) hr).2.2 hlt⟩
theorem pickPosition_eq_none_iff (I : Instance n m) (ω : ValueTable n m) (s : State n m)
    (i : Fin n) : pickPosition I ω s i = none ↔ ∀ j, (i, j) ∈ s.rej := by
  rw [(Basic.pick_inv I ω s i).1]; simp
namespace Basic
theorem partner_spec {μ : Matching n m} {j : Fin m} {i : Fin n} (h : partner μ j = some i) :
    μ i = some j := by
  unfold partner at h; simpa using List.find?_some h
theorem posVal_eq_of {I : Instance n m} {ω : ValueTable n m} {Z : InterviewSet n m}
    {μ : Matching n m} (hμ : IsMatching μ) {i : Fin n} {j : Fin m} (h : μ i = some j) :
    posVal I ω Z μ j = ((uZ I ω Z j i : ℝ) : WithBot ℝ) := by
  unfold posVal; rw [(partner_eq_some_iff hμ i j).2 h]
theorem partner_congr {μ μ' : Matching n m} {j j' : Fin m}
    (h : ∀ i, μ i = some j ↔ μ' i = some j') : partner μ j = partner μ' j' := by
  unfold partner; congr 1; funext i; simp [h i]
theorem acceptInto_eq_some_iff {μ : Matching n m} {i : Fin n} {j : Fin m} (hi : μ i = none)
    (i' : Fin n) (j' : Fin m) :
    acceptInto μ i j i' = some j' ↔ (i' = i ∧ j' = j) ∨ (i' ≠ i ∧ j' ≠ j ∧ μ i' = some j') := by
  unfold acceptInto
  by_cases h1 : i' = i
  · subst h1; simp [eq_comm]
  · by_cases h2 : μ i' = some j
    · simp [h1, h2]; exact fun h e => h e.symm
    · simp only [h1, h2, if_false, false_and, false_or, ne_eq, not_false_eq_true, true_and]
      constructor
      · intro h; exact ⟨fun e => h2 (e ▸ h), h⟩
      · intro h; exact h.2
theorem isMatching_acceptInto {μ : Matching n m} (hμ : IsMatching μ) {i : Fin n} {j : Fin m}
    (hi : μ i = none) : IsMatching (acceptInto μ i j) := by
  intro a b j0 ha hb
  rw [acceptInto_eq_some_iff hi] at ha hb
  rcases ha with ⟨rfl, rfl⟩ | ⟨ha1, ha2, ha3⟩ <;> rcases hb with ⟨rfl, hb⟩ | ⟨hb1, hb2, hb3⟩
  · rfl
  · exact absurd rfl hb2
  · exact absurd hb ha2
  · exact hμ a b j0 ha3 hb3
theorem partner_acceptInto_ne {μ : Matching n m} {i : Fin n} {j j'' : Fin m} (hi : μ i = none)
    (h : j'' ≠ j) : partner (acceptInto μ i j) j'' = partner μ j'' := by
  apply partner_congr
  intro i'
  rw [acceptInto_eq_some_iff hi]
  constructor
  · rintro (⟨_, e⟩ | ⟨_, _, e⟩)
    · exact absurd e h
    · exact e
  · intro e
    right
    refine ⟨fun e' => ?_, h, e⟩
    subst e'; rw [hi] at e; exact absurd e (by simp)
theorem partner_acceptInto_self {μ : Matching n m} (hμ : IsMatching μ) {i : Fin n} {j : Fin m}
    (hi : μ i = none) : partner (acceptInto μ i j) j = some i :=
  (partner_eq_some_iff (isMatching_acceptInto hμ hi) i j).2 (by simp [acceptInto])
theorem posVal_accept_ne {I : Instance n m} {ω : ValueTable n m} {Z : InterviewSet n m}
    {μ : Matching n m} {i : Fin n} {j j'' : Fin m} (hi : μ i = none) (h : j'' ≠ j) :
    posVal I ω Z (acceptInto μ i j) j'' = posVal I ω Z μ j'' := by
  unfold posVal; rw [partner_acceptInto_ne hi h]
theorem posVal_accept_self {I : Instance n m} {ω : ValueTable n m} {Z : InterviewSet n m}
    {μ : Matching n m} (hμ : IsMatching μ) {i : Fin n} {j : Fin m} (hi : μ i = none) :
    posVal I ω Z (acceptInto μ i j) j = ((uZ I ω Z j i : ℝ) : WithBot ℝ) := by
  unfold posVal; rw [partner_acceptInto_self hμ hi]
theorem posVal_accept_ge {I : Instance n m} {ω : ValueTable n m} {Z : InterviewSet n m}
    {μ : Matching n m} (hμ : IsMatching μ) {i : Fin n} {j : Fin m} (hi : μ i = none)
    (hlt : posVal I ω Z μ j < ((uZ I ω Z j i : ℝ) : WithBot ℝ)) (j'' : Fin m) :
    posVal I ω Z μ j'' ≤ posVal I ω Z (acceptInto μ i j) j'' := by
  by_cases h : j'' = j
  · subst h; rw [posVal_accept_self hμ hi]; exact hlt.le
  · rw [posVal_accept_ne hi h]
theorem inv_accept_core {I : Instance n m} {ω : ValueTable n m} {s : State n m} (hs : Inv I ω s)
    {i : Fin n} {j : Fin m} (hi : s.μ i = none) (hZ : (i, j) ∈ s.Z) (hr : (i, j) ∉ s.rej)
    (hlt : posVal I ω s.Z s.μ j < ((uZ I ω s.Z j i : ℝ) : WithBot ℝ))
    (htop : ∀ j', (i, j') ∉ s.rej → vZ I ω s.Z i j' ≤ vZ I ω s.Z i j)
    (R : Finset (Fin n × Fin m)) (hR1 : s.rej ⊆ R)
    (hR2 : ∀ p ∈ R, p ∈ s.rej ∨ (s.μ p.1 = some j ∧ p.2 = j)) :
    Inv I ω ⟨acceptInto s.μ i j, s.Z, R⟩ := by
  refine ⟨isMatching_acceptInto hs.matching hi, ?_, ?_, ?_, ?_⟩
  · intro i' j' h
    rcases (acceptInto_eq_some_iff hi i' j').1 h with ⟨rfl, rfl⟩ | ⟨_, _, h3⟩
    · exact hZ
    · exact hs.matchedZ i' j' h3
  · intro i' j' h hR
    rcases (acceptInto_eq_some_iff hi i' j').1 h with ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
    · rcases hR2 _ hR with h | ⟨h, _⟩
      · exact hr h
      · simp only at h; rw [hi] at h; exact absurd h (by simp)
    · rcases hR2 _ hR with h | ⟨_, h⟩
      · exact hs.matchedNotRej i' j' h3 h
      · exact h2 h
  · intro i' j' hR
    show ((uZ I ω s.Z j' i' : ℝ) : WithBot ℝ) ≤ posVal I ω s.Z (acceptInto s.μ i j) j'
    refine le_trans ?_ (posVal_accept_ge hs.matching hi hlt j')
    rcases hR2 _ hR with h | ⟨h1, h2⟩
    · exact hs.rejValid i' j' h
    · simp only at h1 h2; subst h2
      rw [posVal_eq_of hs.matching h1]
  · intro i' j' h j'' hR
    show vZ I ω s.Z i' j'' ≤ vZ I ω s.Z i' j'
    rcases (acceptInto_eq_some_iff hi i' j').1 h with ⟨rfl, rfl⟩ | ⟨_, _, h3⟩
    · exact htop j'' (fun h' => hR (hR1 h'))
    · exact hs.top i' j' h3 j'' (fun h' => hR (hR1 h'))
theorem inv_accept {I : Instance n m} {ω : ValueTable n m} {s : State n m} (hs : Inv I ω s)
    {i : Fin n} {j : Fin m} (hi : s.μ i = none) (hZ : (i, j) ∈ s.Z) (hr : (i, j) ∉ s.rej)
    (hlt : posVal I ω s.Z s.μ j < ((uZ I ω s.Z j i : ℝ) : WithBot ℝ))
    (htop : ∀ j', (i, j') ∉ s.rej → vZ I ω s.Z i j' ≤ vZ I ω s.Z i j) :
    Inv I ω { s with
      μ := acceptInto s.μ i j
      rej := match partner s.μ j with
        | none => s.rej
        | some i' => insert (i', j) s.rej } := by
  cases hp : partner s.μ j with
  | none =>
    exact inv_accept_core hs hi hZ hr hlt htop s.rej subset_rfl (fun p hp => Or.inl hp)
  | some i0 =>
    have h0 := partner_spec hp
    refine inv_accept_core hs hi hZ hr hlt htop (insert (i0, j) s.rej)
      (Finset.subset_insert _ _) (fun p hp' => ?_)
    rcases Finset.mem_insert.1 hp' with rfl | h
    · exact Or.inr ⟨h0, rfl⟩
    · exact Or.inl h
theorem inv_reject {I : Instance n m} {ω : ValueTable n m} {s : State n m} (hs : Inv I ω s)
    {i : Fin n} {j : Fin m} (hi : s.μ i = none)
    (hle : ((uZ I ω s.Z j i : ℝ) : WithBot ℝ) ≤ posVal I ω s.Z s.μ j) :
    Inv I ω { s with rej := insert (i, j) s.rej } := by
  refine ⟨hs.matching, hs.matchedZ, ?_, ?_, ?_⟩
  · intro i' j' h hR
    rcases Finset.mem_insert.1 hR with e | e
    · simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; rw [hi] at h
      exact absurd h (by simp)
    · exact hs.matchedNotRej i' j' h e
  · intro i' j' hR
    rcases Finset.mem_insert.1 hR with e | e
    · simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; exact hle
    · exact hs.rejValid i' j' e
  · intro i' j' h j'' hR
    exact hs.top i' j' h j'' (fun h' => hR (Finset.mem_insert_of_mem h'))
theorem uZ_insert_of_ne {I : Instance n m} {ω : ValueTable n m} {Z : InterviewSet n m}
    {p : Fin n × Fin m} {i : Fin n} {j : Fin m} (h : (i, j) ≠ p) :
    uZ I ω (insert p Z) j i = uZ I ω Z j i := by
  unfold uZ; simp [Finset.mem_insert, h]
theorem vZ_insert_of_ne {I : Instance n m} {ω : ValueTable n m} {Z : InterviewSet n m}
    {p : Fin n × Fin m} {i : Fin n} {j : Fin m} (h : (i, j) ≠ p) :
    vZ I ω (insert p Z) i j = vZ I ω Z i j := by
  unfold vZ; simp [Finset.mem_insert, h]
theorem posVal_insert {I : Instance n m} {ω : ValueTable n m} {Z : InterviewSet n m}
    {μ : Matching n m} (hZ : ∀ i j, μ i = some j → (i, j) ∈ Z) (p : Fin n × Fin m) (j : Fin m) :
    posVal I ω (insert p Z) μ j = posVal I ω Z μ j := by
  unfold posVal
  cases hp : partner μ j with
  | none => rfl
  | some i =>
    have := hZ i j (partner_spec hp)
    simp [uZ, this]
theorem inv_insert' (I : Instance n m) (ω : ValueTable n m) {s : State n m} (hs : Inv I ω s)
    (i : Fin n) (j : Fin m) (hi : s.μ i = none) (hr : (i, j) ∉ s.rej) :
    Inv I ω { s with Z := insert (i, j) s.Z } := by
  refine ⟨hs.matching, fun i' j' h => Finset.mem_insert_of_mem (hs.matchedZ i' j' h),
    hs.matchedNotRej, ?_, ?_⟩
  · intro i' j' hR
    show ((uZ I ω (insert (i, j) s.Z) j' i' : ℝ) : WithBot ℝ) ≤
      posVal I ω (insert (i, j) s.Z) s.μ j'
    have hne : (i', j') ≠ (i, j) := fun e => hr (e ▸ hR)
    rw [uZ_insert_of_ne hne, posVal_insert hs.matchedZ]
    exact hs.rejValid i' j' hR
  · intro i' j' h j'' hR
    show vZ I ω (insert (i, j) s.Z) i' j'' ≤ vZ I ω (insert (i, j) s.Z) i' j'
    have hii : i' ≠ i := by rintro rfl; rw [hi] at h; exact absurd h (by simp)
    rw [vZ_insert_of_ne (by simp [hii]), vZ_insert_of_ne (by simp [hii])]
    exact hs.top i' j' h j'' hR
theorem unmatched_le (μ : Matching n m) : unmatchedPositions μ ≤ m := by
  unfold unmatchedPositions
  exact (Finset.card_filter_le _ _).trans (by simp)
def potR (s : State n m) : ℕ := s.rej.card + (m - unmatchedPositions s.μ)
theorem unmatched_accept {μ : Matching n m} (hμ : IsMatching μ) {i : Fin n} {j : Fin m}
    (hi : μ i = none) :
    (Finset.univ.filter fun j'' : Fin m => partner (acceptInto μ i j) j'' = none) =
      (Finset.univ.filter fun j'' : Fin m => partner μ j'' = none).erase j := by
  ext j''
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  by_cases h : j'' = j
  · subst h; simp [partner_acceptInto_self hμ hi]
  · simp [h, partner_acceptInto_ne hi h]
theorem potR_accept {I : Instance n m} {ω : ValueTable n m} {s : State n m} (hs : Inv I ω s)
    {i : Fin n} {j : Fin m} (hi : s.μ i = none) :
    potR ({ s with
      μ := acceptInto s.μ i j
      rej := match partner s.μ j with
        | none => s.rej
        | some i' => insert (i', j) s.rej } : State n m) = potR s + 1 := by
  unfold potR
  have hle := unmatched_le s.μ
  have hU : unmatchedPositions (acceptInto s.μ i j) =
      ((Finset.univ.filter fun j'' : Fin m => partner s.μ j'' = none).erase j).card := by
    unfold unmatchedPositions; rw [unmatched_accept hs.matching hi]
  cases hp : partner s.μ j with
  | none =>
    simp only
    have hm : j ∈ (Finset.univ.filter fun j'' : Fin m => partner s.μ j'' = none) := by simp [hp]
    rw [hU, Finset.card_erase_of_mem hm]
    have h1 : 1 ≤ unmatchedPositions s.μ := Finset.card_pos.2 ⟨j, hm⟩
    unfold unmatchedPositions at h1 hle ⊢
    omega
  | some i0 =>
    simp only
    have hm : j ∉ (Finset.univ.filter fun j'' : Fin m => partner s.μ j'' = none) := by simp [hp]
    rw [hU, Finset.erase_eq_of_notMem hm,
      Finset.card_insert_of_notMem (hs.matchedNotRej i0 j (partner_spec hp))]
    unfold unmatchedPositions
    omega
theorem potR_reject {s : State n m} {i : Fin n} {j : Fin m} (hr : (i, j) ∉ s.rej) :
    potR ({ s with rej := insert (i, j) s.rej } : State n m) = potR s + 1 := by
  unfold potR; simp only; rw [Finset.card_insert_of_notMem hr]; omega
theorem stateAt_succ_none {I : Instance n m} {ω : ValueTable n m} {s₀ : State n m} {t : ℕ}
    (h : step I ω (stateAt I ω s₀ t) = none) : stateAt I ω s₀ (t + 1) = stateAt I ω s₀ t := by
  simp only [stateAt, h]
theorem stateAt_succ_some {I : Instance n m} {ω : ValueTable n m} {s₀ : State n m} {t : ℕ}
    {e : StepInfo n m} {s' : State n m} (h : step I ω (stateAt I ω s₀ t) = some (e, s')) :
    stateAt I ω s₀ (t + 1) = s' := by
  simp only [stateAt, h]
end Basic
theorem step_cases (I : Instance n m) (ω : ValueTable n m) (s : State n m) (e : StepInfo n m)
    (s' : State n m) (h : step I ω s = some (e, s')) :
    selectApplicant s = some e.app ∧ pickPosition I ω s e.app = some e.pos ∧
    ((e.act = Act.interview ∧ (e.app, e.pos) ∉ s.Z ∧
        posVal I ω s.Z s.μ e.pos < ((uZ I ω s.Z e.pos e.app : ℝ) : WithBot ℝ) ∧
        s' = { s with Z := insert (e.app, e.pos) s.Z }) ∨
     ((e.act = Act.rejectNoInterview ∨ e.act = Act.proposalRejected) ∧
        ((uZ I ω s.Z e.pos e.app : ℝ) : WithBot ℝ) ≤ posVal I ω s.Z s.μ e.pos ∧
        (e.act = Act.proposalRejected ↔ (e.app, e.pos) ∈ s.Z) ∧
        s' = { s with rej := insert (e.app, e.pos) s.rej }) ∨
     (e.act = Act.proposalAccepted ∧ (e.app, e.pos) ∈ s.Z ∧
        posVal I ω s.Z s.μ e.pos < ((uZ I ω s.Z e.pos e.app : ℝ) : WithBot ℝ) ∧
        s' = { s with
          μ := acceptInto s.μ e.app e.pos
          rej := match partner s.μ e.pos with
            | none => s.rej
            | some i' => insert (i', e.pos) s.rej })) := by
  unfold step at h
  split at h
  · exact absurd h (by simp)
  · next i hsel =>
    split at h
    · exact absurd h (by simp)
    · next j hpick =>
      by_cases h1 : (i, j) ∉ s.Z ∧ posVal I ω s.Z s.μ j < ((uZ I ω s.Z j i : ℝ) : WithBot ℝ)
      · rw [if_pos h1] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hsel, hpick, Or.inl ⟨rfl, h1.1, h1.2, rfl⟩⟩
      · rw [if_neg h1] at h
        by_cases h2 : ((uZ I ω s.Z j i : ℝ) : WithBot ℝ) ≤ posVal I ω s.Z s.μ j
        · rw [if_pos h2] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨hsel, hpick, Or.inr (Or.inl ⟨?_, h2, ?_, rfl⟩)⟩
          · by_cases hz : (i, j) ∈ s.Z <;> simp [hz]
          · by_cases hz : (i, j) ∈ s.Z <;> simp [hz]
        · rw [if_neg h2] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hlt := lt_of_not_ge h2
          refine ⟨hsel, hpick, Or.inr (Or.inr ⟨rfl, ?_, hlt, rfl⟩)⟩
          by_contra hz; exact h1 ⟨hz, hlt⟩
theorem step_eq_none_iff (I : Instance n m) (ω : ValueTable n m) (s : State n m) :
    step I ω s = none ↔ ∀ i, ¬ IsActive s i := by
  constructor
  · intro h
    cases hsel : selectApplicant s with
    | none => exact (selectApplicant_eq_none_iff s).1 hsel
    | some i' =>
      exfalso
      have ha := ((selectApplicant_eq_some_iff s i').1 hsel).1
      cases hpick : pickPosition I ω s i' with
      | none =>
        obtain ⟨j, hj⟩ := ha.2
        exact hj ((pickPosition_eq_none_iff I ω s i').1 hpick j)
      | some j =>
        unfold step at h; simp only [hsel, hpick] at h
        split_ifs at h
  · intro h; unfold step; rw [(selectApplicant_eq_none_iff s).2 h]
theorem inv_empty (I : Instance n m) (ω : ValueTable n m) : Inv I ω (State.empty : State n m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [State.empty, Matching.empty, IsMatching]
theorem step_inv (I : Instance n m) (ω : ValueTable n m) {s s' : State n m} {e : StepInfo n m}
    (hs : Inv I ω s) (h : step I ω s = some (e, s')) : Inv I ω s' := by
  obtain ⟨hsel, hpick, hc⟩ := step_cases I ω s e s' h
  have hi := ((selectApplicant_eq_some_iff s e.app).1 hsel).1.1
  have hp := pickPosition_spec I ω s e.app e.pos hpick
  rcases hc with ⟨_, _, _, rfl⟩ | ⟨_, hle, _, rfl⟩ | ⟨_, hZ, hlt, rfl⟩
  · exact Basic.inv_insert' I ω hs _ _ hi hp.1
  · exact Basic.inv_reject hs hi hle
  · exact Basic.inv_accept hs hi hZ hp.1 hlt hp.2.1
theorem step_pot (I : Instance n m) (ω : ValueTable n m) {s s' : State n m} {e : StepInfo n m}
    (hs : Inv I ω s) (h : step I ω s = some (e, s')) : pot s' = pot s + 1 := by
  obtain ⟨hsel, hpick, hc⟩ := step_cases I ω s e s' h
  have hi := ((selectApplicant_eq_some_iff s e.app).1 hsel).1.1
  have hp := pickPosition_spec I ω s e.app e.pos hpick
  have hpot : ∀ s : State n m, pot s = s.Z.card + Basic.potR s := fun s => by
    unfold pot Basic.potR; omega
  rcases hc with ⟨_, hz, _, rfl⟩ | ⟨_, hle, _, rfl⟩ | ⟨_, hZ, hlt, rfl⟩
  · rw [hpot, hpot]; unfold Basic.potR; simp only
    rw [Finset.card_insert_of_notMem hz]; omega
  · rw [hpot, hpot, Basic.potR_reject hp.1]; simp only; omega
  · rw [hpot, hpot, Basic.potR_accept hs hi]; simp only; omega
theorem pot_le (s : State n m) : pot s ≤ 2 * n * m + m := by
  unfold pot
  have h1 : s.Z.card ≤ n * m := (Finset.card_le_univ _).trans (by simp)
  have h2 : s.rej.card ≤ n * m := (Finset.card_le_univ _).trans (by simp)
  have h3 : m - unmatchedPositions s.μ ≤ m := Nat.sub_le _ _
  have : 2 * n * m = n * m + n * m := by ring
  rw [this]; omega
theorem step_posVal_mono (I : Instance n m) (ω : ValueTable n m) {s s' : State n m}
    {e : StepInfo n m} (hs : Inv I ω s) (h : step I ω s = some (e, s')) (j : Fin m) :
    posVal I ω s.Z s.μ j ≤ posVal I ω s'.Z s'.μ j := by
  obtain ⟨hsel, hpick, hc⟩ := step_cases I ω s e s' h
  have hi := ((selectApplicant_eq_some_iff s e.app).1 hsel).1.1
  rcases hc with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, hlt, rfl⟩
  · exact (Basic.posVal_insert hs.matchedZ _ j).ge
  · exact le_rfl
  · exact Basic.posVal_accept_ge hs.matching hi hlt j
theorem step_Z_sub (I : Instance n m) (ω : ValueTable n m) {s s' : State n m} {e : StepInfo n m}
    (h : step I ω s = some (e, s')) : s.Z ⊆ s'.Z ∧ s.rej ⊆ s'.rej := by
  obtain ⟨_, _, hc⟩ := step_cases I ω s e s' h
  rcases hc with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · exact ⟨Finset.subset_insert _ _, subset_rfl⟩
  · exact ⟨subset_rfl, Finset.subset_insert _ _⟩
  · refine ⟨subset_rfl, ?_⟩
    show s.rej ⊆ (match partner s.μ e.pos with
      | none => s.rej
      | some i' => insert (i', e.pos) s.rej)
    cases partner s.μ e.pos with
    | none => exact subset_rfl
    | some i' => exact Finset.subset_insert _ _
theorem stateAt_add (I : Instance n m) (ω : ValueTable n m) (s₀ : State n m) (a b : ℕ) :
    stateAt I ω s₀ (a + b) = stateAt I ω (stateAt I ω s₀ a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [stateAt, ih]
theorem stateAt_inv (I : Instance n m) (ω : ValueTable n m) {s₀ : State n m} (h : Inv I ω s₀)
    (t : ℕ) : Inv I ω (stateAt I ω s₀ t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rcases hs : step I ω (stateAt I ω s₀ t) with _ | ⟨e, s'⟩
    · rw [Basic.stateAt_succ_none hs]; exact ih
    · rw [Basic.stateAt_succ_some hs]; exact step_inv I ω ih hs
theorem stateAt_stop (I : Instance n m) (ω : ValueTable n m) (s₀ : State n m) (t : ℕ)
    (h : step I ω (stateAt I ω s₀ t) = none) (t' : ℕ) (ht : t ≤ t') :
    stateAt I ω s₀ t' = stateAt I ω s₀ t := by
  induction t', ht using Nat.le_induction with
  | base => rfl
  | succ t' _ ih =>
    rw [Basic.stateAt_succ_none (by rw [ih]; exact h), ih]
theorem terminates_of_inv (I : Instance n m) (ω : ValueTable n m) {s₀ : State n m}
    (h : Inv I ω s₀) : Terminates I ω s₀ := by
  unfold Terminates
  by_contra hne
  have hall : ∀ t ≤ fuel1 n m, step I ω (stateAt I ω s₀ t) ≠ none := by
    intro t ht hnone
    exact hne (by rw [stateAt_stop I ω s₀ t hnone _ ht]; exact hnone)
  have hp : ∀ t ≤ fuel1 n m + 1, pot (stateAt I ω s₀ t) = pot s₀ + t := by
    intro t
    induction t with
    | zero => intro; rfl
    | succ t ih =>
      intro ht
      obtain ⟨⟨e, s'⟩, hs⟩ := Option.ne_none_iff_exists'.1 (hall t (by omega))
      rw [Basic.stateAt_succ_some hs, step_pot I ω (stateAt_inv I ω h t) hs, ih (by omega)]
      ring
  have this : pot (stateAt I ω s₀ (fuel1 n m + 1)) ≤ fuel1 n m := pot_le _
  rw [hp _ le_rfl] at this; omega
theorem numIters_spec (I : Instance n m) (ω : ValueTable n m) {s₀ : State n m} (h : Inv I ω s₀) :
    numIters I ω s₀ ≤ fuel1 n m ∧ step I ω (stateAt I ω s₀ (numIters I ω s₀)) = none ∧
      ∀ t < numIters I ω s₀, step I ω (stateAt I ω s₀ t) ≠ none := by
  have hT := terminates_of_inv I ω h
  unfold Terminates at hT
  unfold numIters
  cases hf : (List.range (fuel1 n m + 1)).find?
      (fun t => (step I ω (stateAt I ω s₀ t)).isNone) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp [hT]) (hf (fuel1 n m) (by simp))
  | some t0 =>
    rw [List.find?_range_eq_some] at hf
    obtain ⟨h1, h2, h3⟩ := hf
    simp only [Option.getD_some]
    refine ⟨by simpa [Nat.lt_succ_iff] using h2, by simpa using h1, fun t ht => ?_⟩
    have := h3 t ht
    intro hn; rw [hn] at this; simp at this
theorem stateAt_eq_final (I : Instance n m) (ω : ValueTable n m) {s₀ : State n m}
    (h : Inv I ω s₀) (t : ℕ) (ht : numIters I ω s₀ ≤ t) :
    stateAt I ω s₀ t = finalState I ω s₀ := by
  obtain ⟨h1, h2, _⟩ := numIters_spec I ω h
  unfold finalState
  rw [stateAt_stop I ω s₀ _ h2 t ht, stateAt_stop I ω s₀ _ h2 _ h1]
namespace Basic
theorem stable_of_stuck {I : Instance n m} {ω : ValueTable n m} {s : State n m} (hs : Inv I ω s)
    (h : ∀ i, s.μ i = none → ∀ j, (i, j) ∈ s.rej) : IsInterimStable I ω s.Z s.μ := by
  refine ⟨hs.matching, hs.matchedZ, fun i j ⟨_, happ, hpos⟩ => ?_⟩
  by_cases hr : (i, j) ∈ s.rej
  · exact absurd (hs.rejValid i j hr) (not_le.2 hpos)
  · cases hμ : s.μ i with
    | none => exact hr (h i hμ j)
    | some j0 =>
      have ht := hs.top i j0 hμ j hr
      unfold appVal at happ; rw [hμ] at happ
      exact absurd (WithBot.coe_lt_coe.1 happ) (not_lt.2 ht)
end Basic
theorem stable_of_step_none (I : Instance n m) (ω : ValueTable n m) {s : State n m}
    (hs : Inv I ω s) (h : step I ω s = none) : IsInterimStable I ω s.Z s.μ := by
  rw [step_eq_none_iff] at h
  refine Basic.stable_of_stuck hs (fun i hi j => ?_)
  by_contra hr; exact h i ⟨hi, j, hr⟩
theorem final_stable (I : Instance n m) (ω : ValueTable n m) {s₀ : State n m} (h : Inv I ω s₀) :
    Terminates I ω s₀ ∧ IsInterimStable I ω (finalState I ω s₀).Z (finalState I ω s₀).μ := by
  have hT := terminates_of_inv I ω h
  exact ⟨hT, stable_of_step_none I ω (stateAt_inv I ω h _) hT⟩
theorem lemma3 (I : Instance n m) (ω : ValueTable n m) :
    Terminates I ω State.empty ∧ alg1T I ω ≤ fuel1 n m ∧
      IsInterimStable I ω (alg1 I ω).Z (alg1 I ω).μ := by
  have h := final_stable I ω (inv_empty I ω)
  exact ⟨h.1, (numIters_spec I ω (inv_empty I ω)).1, h.2⟩
namespace Basic
noncomputable def daF (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m)
    (s : State n m) (i : Fin n) (best : Option (Fin m)) (j : Fin m) : Option (Fin m) :=
  if (i, j) ∈ L ∧ (i, j) ∉ s.rej then
    match best with
    | none => some j
    | some b => if vZ I ω s.Z i b < vZ I ω s.Z i j then some j else some b
  else best
theorem daTop_eq_fold (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m)
    (s : State n m) (i : Fin n) :
    daTop I ω L s i = (List.finRange m).foldl (daF I ω L s i) none := rfl
def DInv (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m) (s : State n m) (i : Fin n)
    (r : Option (Fin m)) (l : List (Fin m)) : Prop :=
  (r = none ↔ ∀ j ∈ l, ¬ ((i, j) ∈ L ∧ (i, j) ∉ s.rej)) ∧
  ∀ b, r = some b → (i, b) ∈ L ∧ (i, b) ∉ s.rej ∧ ∀ j' ∈ l, (i, j') ∈ L → (i, j') ∉ s.rej →
    vZ I ω s.Z i j' ≤ vZ I ω s.Z i b
theorem da_all (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m) (s : State n m)
    (i : Fin n) (l : List (Fin m)) : DInv I ω L s i (l.foldl (daF I ω L s i) none) l := by
  induction l using List.reverseRecOn with
  | nil => refine ⟨by simp, fun b hb => ?_⟩; simp at hb
  | append_singleton l a ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    obtain ⟨hn, hs⟩ := ih
    generalize l.foldl (daF I ω L s i) none = best at hn hs
    unfold daF
    by_cases ha : (i, a) ∈ L ∧ (i, a) ∉ s.rej
    · rw [if_pos ha]
      cases best with
      | none =>
        have hall := hn.1 rfl
        refine ⟨by simp [ha], fun b hb => ?_⟩
        simp only [Option.some.injEq] at hb; subst hb
        refine ⟨ha.1, ha.2, fun j' hj' hL hr => ?_⟩
        rcases List.mem_append.1 hj' with hj' | hj'
        · exact absurd ⟨hL, hr⟩ (hall j' hj')
        · simp at hj'; subst hj'; exact le_rfl
      | some b =>
        obtain ⟨hbL, hbr, hb3⟩ := hs b rfl
        dsimp only
        split_ifs with hc
        · refine ⟨by simp [ha], fun b' hb' => ?_⟩
          simp only [Option.some.injEq] at hb'; subst hb'
          refine ⟨ha.1, ha.2, fun j' hj' hL hr => ?_⟩
          rcases List.mem_append.1 hj' with hj' | hj'
          · exact (hb3 j' hj' hL hr).trans hc.le
          · simp at hj'; subst hj'; exact le_rfl
        · refine ⟨by simp [ha], fun b' hb' => ?_⟩
          simp only [Option.some.injEq] at hb'; subst hb'
          refine ⟨hbL, hbr, fun j' hj' hL hr => ?_⟩
          rcases List.mem_append.1 hj' with hj' | hj'
          · exact hb3 j' hj' hL hr
          · simp at hj'; subst hj'; exact not_lt.1 hc
    · rw [if_neg ha]
      refine ⟨?_, fun b hb => ?_⟩
      · rw [hn]; constructor
        · intro h j hj; rcases List.mem_append.1 hj with hj | hj
          · exact h j hj
          · simp at hj; subst hj; exact ha
        · intro h j hj; exact h j (List.mem_append_left _ hj)
      · obtain ⟨h1, h2, h3⟩ := hs b hb
        refine ⟨h1, h2, fun j' hj' hL hr => ?_⟩
        rcases List.mem_append.1 hj' with hj' | hj'
        · exact h3 j' hj' hL hr
        · simp at hj'; subst hj'; exact absurd ⟨hL, hr⟩ ha
theorem daTop_inv (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m) (s : State n m)
    (i : Fin n) : DInv I ω L s i (daTop I ω L s i) (List.finRange m) := by
  rw [daTop_eq_fold]; exact da_all I ω L s i _
end Basic
theorem daStep_cases (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m) (s : State n m)
    (e : StepInfo n m) (s' : State n m) (h : daStep I ω L s = some (e, s')) :
    s.μ e.app = none ∧ (e.app, e.pos) ∈ L ∧ (e.app, e.pos) ∉ s.rej ∧
    (∀ j', (e.app, j') ∈ L → (e.app, j') ∉ s.rej → vZ I ω s.Z e.app j' ≤ vZ I ω s.Z e.app e.pos) ∧
    ((e.act = Act.proposalAccepted ∧
        posVal I ω s.Z s.μ e.pos < ((uZ I ω s.Z e.pos e.app : ℝ) : WithBot ℝ) ∧
        s' = { s with
          μ := acceptInto s.μ e.app e.pos
          rej := match partner s.μ e.pos with
            | none => s.rej
            | some i' => insert (i', e.pos) s.rej }) ∨
     (e.act = Act.proposalRejected ∧
        ((uZ I ω s.Z e.pos e.app : ℝ) : WithBot ℝ) ≤ posVal I ω s.Z s.μ e.pos ∧
        s' = { s with rej := insert (e.app, e.pos) s.rej })) := by
  unfold daStep at h
  split at h
  · exact absurd h (by simp)
  · next i hf =>
    split at h
    · exact absurd h (by simp)
    · next j hj =>
      have hi : s.μ i = none := by
        have := List.find?_some hf; simp only [decide_eq_true_eq] at this; exact this.1
      obtain ⟨hjL, hjr, hmax⟩ := (Basic.daTop_inv I ω L s i).2 j hj
      have hmax' : ∀ j', (i, j') ∈ L → (i, j') ∉ s.rej → vZ I ω s.Z i j' ≤ vZ I ω s.Z i j :=
        fun j' => hmax j' (List.mem_finRange _)
      by_cases h1 : posVal I ω s.Z s.μ j < ((uZ I ω s.Z j i : ℝ) : WithBot ℝ)
      · rw [if_pos h1] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hi, hjL, hjr, hmax', Or.inl ⟨rfl, h1, rfl⟩⟩
      · rw [if_neg h1] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hi, hjL, hjr, hmax', Or.inr ⟨rfl, not_lt.1 h1, rfl⟩⟩
theorem daStep_eq_none_iff (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m)
    (s : State n m) :
    daStep I ω L s = none ↔ ∀ i, s.μ i = none → ∀ j, (i, j) ∈ L → (i, j) ∈ s.rej := by
  constructor
  · intro h
    unfold daStep at h
    split at h
    · next hf =>
      intro i hi j hL
      have := List.find?_eq_none.1 hf i (List.mem_finRange i)
      by_contra hr
      exact this (by simp only [decide_eq_true_eq]; exact ⟨hi, j, hL, hr⟩)
    · next i hf =>
      exfalso
      have := List.find?_some hf
      simp only [decide_eq_true_eq] at this
      obtain ⟨_, j, hL, hr⟩ := this
      split at h
      · next hn =>
        exact ((Basic.daTop_inv I ω L s i).1.1 hn) j (List.mem_finRange _) ⟨hL, hr⟩
      · split_ifs at h
  · intro h
    unfold daStep
    have : (List.finRange n).find?
        (fun i => decide (s.μ i = none ∧ ∃ j, (i, j) ∈ L ∧ (i, j) ∉ s.rej)) = none := by
      rw [List.find?_eq_none]
      intro i _
      simp only [decide_eq_true_eq, not_and, not_exists]
      intro hi j hL hr; exact hr (h i hi j hL)
    rw [this]
theorem daStep_inv (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m)
    {s s' : State n m} {e : StepInfo n m} (hs : Inv I ω s) (hL : ListsOK I ω s.Z L)
    (h : daStep I ω L s = some (e, s')) : Inv I ω s' ∧ s'.Z = s.Z := by
  obtain ⟨hi, hjL, hjr, hmax, hc⟩ := daStep_cases I ω L s e s' h
  rcases hc with ⟨_, hlt, rfl⟩ | ⟨_, hle, rfl⟩
  · refine ⟨Basic.inv_accept hs hi (hL.1 _ hjL) hjr hlt (fun j' hr => ?_), rfl⟩
    by_cases hj' : (e.app, j') ∈ L
    · exact hmax j' hj' hr
    · exact hL.2 _ _ _ hjL hj'
  · exact ⟨Basic.inv_reject hs hi hle, rfl⟩
namespace Basic
theorem daStep_potR (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m)
    {s s' : State n m} {e : StepInfo n m} (hs : Inv I ω s)
    (h : daStep I ω L s = some (e, s')) : potR s' = potR s + 1 := by
  obtain ⟨hi, _, hjr, _, hc⟩ := daStep_cases I ω L s e s' h
  rcases hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact potR_accept hs hi
  · exact potR_reject hjr
theorem potR_le (s : State n m) : potR s ≤ fuelDA n m := by
  unfold potR fuelDA
  have h2 : s.rej.card ≤ n * m := (Finset.card_le_univ _).trans (by simp)
  have h3 : m - unmatchedPositions s.μ ≤ m := Nat.sub_le _ _
  omega
theorem daLog_spec (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m) (f : ℕ) :
    ∀ s : State n m, Inv I ω s → ListsOK I ω s.Z L →
      Inv I ω (daLog I ω L f s).2 ∧ (daLog I ω L f s).2.Z = s.Z ∧
        (daStep I ω L (daLog I ω L f s).2 = none ∨ potR s + f ≤ potR (daLog I ω L f s).2) := by
  induction f with
  | zero => intro s hs _; exact ⟨hs, rfl, Or.inr le_rfl⟩
  | succ f ih =>
    intro s hs hL
    cases hd : daStep I ω L s with
    | none =>
      have : daLog I ω L (f + 1) s = ([], s) := by simp only [daLog, hd]
      rw [this]; exact ⟨hs, rfl, Or.inl hd⟩
    | some p =>
      obtain ⟨e, s'⟩ := p
      have : (daLog I ω L (f + 1) s).2 = (daLog I ω L f s').2 := by simp only [daLog, hd]
      rw [this]
      obtain ⟨hs', hZ⟩ := daStep_inv I ω L hs hL hd
      obtain ⟨h1, h2, h3⟩ := ih s' hs' (hZ ▸ hL)
      refine ⟨h1, h2.trans hZ, ?_⟩
      rcases h3 with h3 | h3
      · exact Or.inl h3
      · right; rw [daStep_potR I ω L hs hd] at h3; omega
end Basic
theorem daRun_spec (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m) {s : State n m}
    (hs : Inv I ω s) (hL : ListsOK I ω s.Z L) :
    Inv I ω (daRun I ω L s) ∧ (daRun I ω L s).Z = s.Z ∧ daStep I ω L (daRun I ω L s) = none := by
  obtain ⟨h1, h2, h3⟩ := Basic.daLog_spec I ω L (fuelDA n m) s hs hL
  refine ⟨h1, h2, ?_⟩
  rcases h3 with h3 | h3
  · exact h3
  · unfold daRun
    cases hd : daStep I ω L (daLog I ω L (fuelDA n m) s).2 with
    | none => rfl
    | some p =>
      exfalso
      obtain ⟨e, s'⟩ := p
      have := Basic.daStep_potR I ω L h1 hd
      have := Basic.potR_le s'
      omega
theorem truncated_ok (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m) :
    ListsOK I ω Z (truncatedLists I ω Z) := by
  refine ⟨fun p hp => (Finset.mem_filter.1 hp).1, fun i j j' hj hj' => ?_⟩
  simp only [truncatedLists, Finset.mem_filter] at hj hj'
  obtain ⟨_, hjr⟩ := hj
  by_cases hz : (i, j') ∈ Z
  · have hn : ¬ ∀ j'', (i, j'') ∉ Z → RanksAbove I ω Z i j' j'' := fun h => hj' ⟨hz, h⟩
    rw [not_forall] at hn
    obtain ⟨j'', hn⟩ := hn
    rw [Classical.not_imp] at hn
    obtain ⟨hj''Z, hnr⟩ := hn
    have h1 := hjr j'' hj''Z
    unfold RanksAbove at h1 hnr
    rw [not_or, not_lt] at hnr
    rcases h1 with h1 | ⟨h1, _⟩
    · exact hnr.1.trans h1.le
    · exact hnr.1.trans h1.ge
  · rcases hjr j' hz with h | ⟨h, _⟩
    · exact h.le
    · exact h.ge
theorem full_ok (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m)
    (hZ : ∀ p, p ∈ Z) : ListsOK I ω Z fullLists :=
  ⟨fun p _ => hZ p, fun i j j' _ hj' => absurd (Finset.mem_univ _) hj'⟩
theorem stable_of_daStep_none_full (I : Instance n m) (ω : ValueTable n m) {s : State n m}
    (hs : Inv I ω s) (h : daStep I ω fullLists s = none) : IsInterimStable I ω s.Z s.μ := by
  rw [daStep_eq_none_iff] at h
  exact Basic.stable_of_stuck hs (fun i hi j => h i hi j (Finset.mem_univ _))
theorem inv_insert (I : Instance n m) (ω : ValueTable n m) {s : State n m} (hs : Inv I ω s)
    (i : Fin n) (j : Fin m) (hi : s.μ i = none) (hr : (i, j) ∉ s.rej) :
    Inv I ω { s with Z := insert (i, j) s.Z } := Basic.inv_insert' I ω hs i j hi hr
theorem ld_le_unhappy (I : Instance n m) (ω : ValueTable n m) {s : State n m} (hs : Inv I ω s)
    (hl : ∀ i j, (i, j) ∈ s.Z → I.V i j < ω.1 i j → s.μ i = some j) :
    (ldCells I ω s.Z).card ≤ unhappyPositions I ω s := by
  unfold ldCells unhappyPositions
  refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp
    obtain ⟨hpZ, hv, hu⟩ := hp
    have hμ := hl p.1 p.2 hpZ hv
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rintro ⟨i', hi', hlike⟩
    have := (partner_eq_some_iff hs.matching i' p.2).1 hi'
    have he : i' = p.1 := hs.matching i' p.1 p.2 this hμ
    subst he
    exact hu hlike.2
  · intro p hp q hq he
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
    have h1 := hl p.1 p.2 hp.1 hp.2.1
    have h2 := hl q.1 q.2 hq.1 hq.2.1
    rw [← he] at h2
    exact Prod.ext (hs.matching _ _ _ h1 h2) he
theorem liked_card (I : Instance n m) (ω : ValueTable n m) {s : State n m} (hs : Inv I ω s)
    (hl : ∀ i j, (i, j) ∈ s.Z → (I.V i j < ω.1 i j ↔ s.μ i = some j)) :
    (likedCells I ω s.Z).card + unmatchedPositions s.μ = m := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun j => partner s.μ j = none)
  rw [Finset.card_univ, Fintype.card_fin] at hsplit
  unfold unmatchedPositions
  suffices hc : (likedCells I ω s.Z).card =
      (Finset.univ.filter fun j : Fin m => ¬ partner s.μ j = none).card by omega
  unfold likedCells
  refine Finset.card_nbij Prod.snd ?_ ?_ ?_
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp
    have hμ := (hl p.1 p.2 hp.1).1 hp.2
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rw [(partner_eq_some_iff hs.matching p.1 p.2).2 hμ]; simp
  · intro p hp q hq he
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
    have h1 := (hl p.1 p.2 hp.1).1 hp.2
    have h2 := (hl q.1 q.2 hq.1).1 hq.2
    rw [← he] at h2
    exact Prod.ext (hs.matching _ _ _ h1 h2) he
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hj
    have hμ := Basic.partner_spec hi
    have hZ := hs.matchedZ i j hμ
    refine ⟨(i, j), ?_, rfl⟩
    simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨hZ, (hl i j hZ).2 hμ⟩
end InterviewSched

end IS_Basic

section IS_DA
set_option autoImplicit false
open Classical MeasureTheory
open scoped ENNReal
namespace InterviewSched
variable {n m : ℕ}
namespace DA
structure J (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m) (μ₀ : Matching n m)
    (s : State n m) : Prop where
  Zeq : s.Z = Z
  matching : IsMatching s.μ
  matchedZ : ∀ i j, s.μ i = some j → (i, j) ∈ Z
  matchedNotRej : ∀ i j, s.μ i = some j → (i, j) ∉ s.rej
  rejValid : ∀ i j, (i, j) ∈ s.rej → ((uZ I ω Z j i : ℝ) : WithBot ℝ) ≤ posVal I ω Z s.μ j
  top : ∀ i j, s.μ i = some j → ∀ j', (i, j') ∈ Z → (i, j') ∉ s.rej →
    vZ I ω Z i j' ≤ vZ I ω Z i j
  opt : ∀ i j, μ₀ i = some j → (i, j) ∉ s.rej
def matched (μ : Matching n m) : Finset (Fin m) := Finset.univ.filter fun j => ∃ i, μ i = some j
def Φ (s : State n m) : ℕ := s.rej.card + (matched s.μ).card
theorem Φ_le (s : State n m) : Φ s ≤ n * m + m := by
  unfold Φ matched
  have h1 : s.rej.card ≤ n * m := by
    have := Finset.card_le_univ s.rej
    simpa using this
  have h2 : (Finset.univ.filter fun j : Fin m => ∃ i, s.μ i = some j).card ≤ m := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun j => ∃ i, s.μ i = some j)
    simpa using this
  omega
theorem isMatching_acceptInto {μ : Matching n m} (hμ : IsMatching μ) (i : Fin n) (j : Fin m) :
    IsMatching (acceptInto μ i j) := by
  intro x y k hx hy
  simp only [acceptInto] at hx hy
  by_cases hxi : x = i <;> by_cases hyi : y = i
  · rw [hxi, hyi]
  · simp only [hxi, if_true] at hx
    simp only [hyi, if_false] at hy
    cases hx
    split_ifs at hy with h <;> simp_all
  · simp only [hyi, if_true] at hy
    simp only [hxi, if_false] at hx
    cases hy
    split_ifs at hx with h <;> simp_all
  · simp only [hxi, hyi, if_false] at hx hy
    split_ifs at hx hy <;> simp_all
    exact hμ x y k hx hy
theorem partner_acceptInto_ne {μ : Matching n m} (hμ : IsMatching μ) {i : Fin n} (hi : μ i = none)
    {j y : Fin m} (hy : y ≠ j) : partner (acceptInto μ i j) y = partner μ y := by
  have hμ' := isMatching_acceptInto hμ i j
  rcases h : partner μ y with _ | x
  · rw [partner_eq_none_iff] at h ⊢
    intro x hx
    simp only [acceptInto] at hx
    split_ifs at hx with h1 h2
    · cases hx; exact hy rfl
    · exact h x hx
  · rw [partner_eq_some_iff hμ] at h
    rw [partner_eq_some_iff hμ']
    have hxi : x ≠ i := by rintro rfl; rw [hi] at h; cases h
    have hxj : μ x ≠ some j := by rw [h]; intro h'; cases h'; exact hy rfl
    simp [acceptInto, hxi, h, hy]
theorem partner_acceptInto_self {μ : Matching n m} (hμ : IsMatching μ) (i : Fin n) (j : Fin m) :
    partner (acceptInto μ i j) j = some i := by
  rw [partner_eq_some_iff (isMatching_acceptInto hμ i j)]
  simp [acceptInto]
theorem matched_acceptInto {μ : Matching n m} {i : Fin n} (hi : μ i = none) (j : Fin m) :
    matched μ ⊆ matched (acceptInto μ i j) ∧ j ∈ matched (acceptInto μ i j) := by
  constructor
  · intro y hy
    simp only [matched, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    obtain ⟨x, hx⟩ := hy
    by_cases hyj : y = j
    · exact ⟨i, by simp [acceptInto, hyj]⟩
    · have hxi : x ≠ i := by rintro rfl; rw [hi] at hx; cases hx
      have hxj : μ x ≠ some j := by rw [hx]; intro h'; cases h'; exact hyj rfl
      exact ⟨x, by simp [acceptInto, hxi, hx, hyj]⟩
  · simp only [matched, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, by simp [acceptInto]⟩
variable (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m) (μ₀ : Matching n m)
theorem vZ_strict (hties : NoRealizedTies I ω Z) {a : Fin n} {b b' : Fin m} (hab : (a, b) ∈ Z)
    (hne : b' ≠ b) (hle : vZ I ω Z a b' ≤ vZ I ω Z a b) : vZ I ω Z a b' < vZ I ω Z a b := by
  refine lt_of_le_of_ne hle ?_
  have h := (hties a b hab).1 b' hne
  have : vZ I ω Z a b = ω.1 a b := by simp [vZ, hab]
  rw [this]; exact h
theorem uZ_strict (hties : NoRealizedTies I ω Z) {a a' : Fin n} {b : Fin m} (hab : (a, b) ∈ Z)
    (hne : a' ≠ a) (hle : uZ I ω Z b a' ≤ uZ I ω Z b a) : uZ I ω Z b a' < uZ I ω Z b a := by
  refine lt_of_le_of_ne hle ?_
  have h := (hties a b hab).2 a' hne
  have : uZ I ω Z b a = ω.2 b a := by simp [uZ, hab]
  rw [this]; exact h
theorem no_block (hμ : IsInterimStable I ω Z μ₀) {i i' : Fin n} {j j₀ : Fin m}
    (h0 : μ₀ i = some j₀) (h1 : μ₀ i' = some j) (hv : vZ I ω Z i j₀ < vZ I ω Z i j)
    (hu : uZ I ω Z j i' < uZ I ω Z j i) : False := by
  have hne : μ₀ i ≠ some j := by
    intro h; rw [h0] at h; cases h; exact lt_irrefl _ hv
  apply hμ.2.2 i j
  refine ⟨hne, ?_, ?_⟩
  · simp only [appVal, h0]; exact_mod_cast hv
  · have : partner μ₀ j = some i' := (partner_eq_some_iff hμ.1 i' j).2 h1
    simp only [posVal, this]; exact_mod_cast hu
theorem step_J (hties : NoRealizedTies I ω Z) (hμ : IsInterimStable I ω Z μ₀)
    (hdom : ∀ i, ∃ j, μ₀ i = some j) {s s' : State n m} {e : StepInfo n m}
    (hs : J I ω Z μ₀ s) (h : daStep I ω Z s = some (e, s')) : J I ω Z μ₀ s' ∧ Φ s < Φ s' := by
  obtain ⟨hun, hL, hnr, htop, hc⟩ := daStep_cases I ω Z s e s' h
  have hZ := hs.Zeq
  rw [hZ] at htop hc
  obtain ⟨i, j, act⟩ := e
  simp only at hun hL hnr htop hc
  rcases hc with ⟨-, hacc, rfl⟩ | ⟨-, hrej, rfl⟩
  · 
    rcases hp : partner s.μ j with _ | i'
    · simp only
      have hsub := matched_acceptInto hun j
      have hjn : j ∉ matched s.μ := by
        simp only [matched, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
        exact (partner_eq_none_iff _ _).1 hp
      refine ⟨⟨rfl, isMatching_acceptInto hs.matching i j, ?_, ?_, ?_, ?_, hs.opt⟩, ?_⟩
      · intro x y hxy
        simp only [acceptInto] at hxy
        split_ifs at hxy with h1 h2
        · cases hxy; rw [h1]; exact hL
        · exact hs.matchedZ x y hxy
      · intro x y hxy
        simp only [acceptInto] at hxy
        split_ifs at hxy with h1 h2
        · cases hxy; rw [h1]; exact hnr
        · exact hs.matchedNotRej x y hxy
      · intro x y hxy
        by_cases hyj : y = j
        · exfalso
          rw [hyj] at hxy
          have := hs.rejValid x j hxy
          rw [show posVal I ω Z s.μ j = ⊥ by simp [posVal, hp]] at this
          simp at this
        · rw [show posVal I ω Z (acceptInto s.μ i j) y = posVal I ω Z s.μ y by
            simp only [posVal, partner_acceptInto_ne hs.matching hun hyj]]
          exact hs.rejValid x y hxy
      · intro x y hxy y' hy' hr
        simp only [acceptInto] at hxy
        split_ifs at hxy with h1 h2
        · cases hxy; subst h1; exact htop y' hy' hr
        · exact hs.top x y hxy y' hy' hr
      · unfold Φ
        have : (matched s.μ).card < (matched (acceptInto s.μ i j)).card :=
          Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub.1).2 ⟨j, hsub.2, hjn⟩)
        simp only
        omega
    · simp only
      have hi'j : s.μ i' = some j := (partner_eq_some_iff hs.matching i' j).1 hp
      have hii' : i ≠ i' := by rintro rfl; rw [hun] at hi'j; cases hi'j
      have hsub := matched_acceptInto hun j
      have hpv : posVal I ω Z s.μ j = ((uZ I ω Z j i' : ℝ) : WithBot ℝ) := by simp [posVal, hp]
      rw [hpv] at hacc
      have hacc' : uZ I ω Z j i' < uZ I ω Z j i := by exact_mod_cast hacc
      refine ⟨⟨rfl, isMatching_acceptInto hs.matching i j, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro x y hxy
        simp only [acceptInto] at hxy
        split_ifs at hxy with h1 h2
        · cases hxy; rw [h1]; exact hL
        · exact hs.matchedZ x y hxy
      · intro x y hxy
        simp only [acceptInto] at hxy
        split_ifs at hxy with h1 h2
        · cases hxy; rw [h1]; simp only [Finset.mem_insert, not_or]
          exact ⟨fun h => hii' (Prod.mk.inj h).1, hnr⟩
        · simp only [Finset.mem_insert, not_or]
          refine ⟨?_, hs.matchedNotRej x y hxy⟩
          intro h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact h2 hxy
      · have hnew : posVal I ω Z (acceptInto s.μ i j) j = ((uZ I ω Z j i : ℝ) : WithBot ℝ) := by
          simp [posVal, partner_acceptInto_self hs.matching i j]
        intro x y hxy
        simp only [Finset.mem_insert] at hxy
        by_cases hyj : y = j
        · subst hyj
          rw [hnew]
          rcases hxy with h | h
          · obtain ⟨rfl, -⟩ := Prod.mk.inj h; exact_mod_cast hacc'.le
          · have := hs.rejValid x y h
            rw [hpv] at this
            exact this.trans (by exact_mod_cast hacc'.le)
        · rcases hxy with h | h
          · exact absurd (Prod.mk.inj h).2 hyj
          · rw [show posVal I ω Z (acceptInto s.μ i j) y = posVal I ω Z s.μ y by
              simp only [posVal, partner_acceptInto_ne hs.matching hun hyj]]
            exact hs.rejValid x y h
      · intro x y hxy y' hy' hr
        simp only [Finset.mem_insert, not_or] at hr
        simp only [acceptInto] at hxy
        split_ifs at hxy with h1 h2
        · cases hxy; subst h1; exact htop y' hy' hr.2
        · exact hs.top x y hxy y' hy' hr.2
      · intro x y hxy
        simp only [Finset.mem_insert, not_or]
        refine ⟨?_, hs.opt x y hxy⟩
        intro h; obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2] at hxy
        obtain ⟨j₀, h0⟩ := hdom i
        have hij₀ : (i, j₀) ∈ Z := hμ.2.1 i j₀ h0
        have hj₀ : j₀ ≠ j := by
          rintro rfl; exact hii' (hμ.1 i i' j₀ h0 hxy)
        have hle := htop j₀ hij₀ (hs.opt i j₀ h0)
        have hlt := vZ_strict I ω Z hties hL hj₀ hle
        exact no_block I ω Z μ₀ hμ h0 hxy hlt hacc'
      · unfold Φ
        have hnot : (i', j) ∉ s.rej := hs.matchedNotRej i' j hi'j
        have h1 : (insert (i', j) s.rej).card = s.rej.card + 1 := Finset.card_insert_of_notMem hnot
        have h2 := Finset.card_le_card hsub.1
        simp only
        omega
  · 
    have hpos : ∃ i'', partner s.μ j = some i'' := by
      rcases hp : partner s.μ j with _ | i''
      · simp [posVal, hp] at hrej
      · exact ⟨i'', rfl⟩
    obtain ⟨i'', hp⟩ := hpos
    have hi''j : s.μ i'' = some j := (partner_eq_some_iff hs.matching i'' j).1 hp
    have hii'' : i ≠ i'' := by rintro rfl; rw [hun] at hi''j; cases hi''j
    have hpv : posVal I ω Z s.μ j = ((uZ I ω Z j i'' : ℝ) : WithBot ℝ) := by simp [posVal, hp]
    rw [hpv] at hrej
    have hrej' : uZ I ω Z j i ≤ uZ I ω Z j i'' := by exact_mod_cast hrej
    refine ⟨⟨rfl, hs.matching, hs.matchedZ, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro x y hxy
      simp only [Finset.mem_insert, not_or]
      refine ⟨?_, hs.matchedNotRej x y hxy⟩
      intro h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rw [hun] at hxy; cases hxy
    · intro x y hxy
      simp only [Finset.mem_insert] at hxy
      rcases hxy with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rw [hpv]; exact_mod_cast hrej'
      · exact hs.rejValid x y h
    · intro x y hxy y' hy' hr
      simp only [Finset.mem_insert, not_or] at hr
      exact hs.top x y hxy y' hy' hr.2
    · intro x y hxy
      simp only [Finset.mem_insert, not_or]
      refine ⟨?_, hs.opt x y hxy⟩
      intro h; obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2] at hxy
      obtain ⟨j₀, h0⟩ := hdom i''
      have hj₀ : j₀ ≠ j := by
        rintro rfl; exact hii'' (hμ.1 i i'' j₀ hxy h0)
      have hi''Z : (i'', j) ∈ Z := hs.matchedZ i'' j hi''j
      have hle := hs.top i'' j hi''j j₀ (hμ.2.1 i'' j₀ h0) (hs.opt i'' j₀ h0)
      have hlt := vZ_strict I ω Z hties hi''Z hj₀ hle
      have hult := uZ_strict I ω Z hties hi''Z hii'' hrej'
      exact no_block I ω Z μ₀ hμ h0 hxy hlt hult
    · unfold Φ
      have h1 : (insert (i, j) s.rej).card = s.rej.card + 1 := Finset.card_insert_of_notMem hnr
      simp only
      omega
theorem run_J (hties : NoRealizedTies I ω Z) (hμ : IsInterimStable I ω Z μ₀)
    (hdom : ∀ i, ∃ j, μ₀ i = some j) (f : ℕ) :
    ∀ s : State n m, J I ω Z μ₀ s → J I ω Z μ₀ (daLog I ω Z f s).2 ∧
      (daStep I ω Z (daLog I ω Z f s).2 = none ∨ Φ s + f ≤ Φ (daLog I ω Z f s).2) := by
  induction f with
  | zero => intro s hs; exact ⟨hs, Or.inr (by simp [daLog])⟩
  | succ f ih =>
    intro s hs
    rcases h : daStep I ω Z s with _ | ⟨e, s'⟩
    · simp [daLog, h, hs]
    · simp only [daLog, h]
      obtain ⟨hs', hlt⟩ := step_J I ω Z μ₀ hties hμ hdom hs h
      obtain ⟨h1, h2⟩ := ih s' hs'
      refine ⟨h1, ?_⟩
      rcases h2 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (by omega)
end DA
theorem da_interviewed_stable (I : Instance n m) (hI : I.ApplicantsExAnteEquiv)
    (ω : ValueTable n m) (Z : InterviewSet n m) (hties : NoRealizedTies I ω Z) (μ : Matching n m)
    (hμ : IsInterimStable I ω Z μ) (hlike : ∀ i, ∃ j, μ i = some j ∧ LikesApp I ω Z i j) :
    IsInterimStable I ω Z (daFromEmpty I ω Z (interviewedLists Z)) := by
  obtain ⟨V0, hV0⟩ := hI
  have hdom : ∀ i, ∃ j, μ i = some j := fun i => by
    obtain ⟨j, h, -⟩ := hlike i; exact ⟨j, h⟩
  let s0 : State n m := ⟨Matching.empty, Z, ∅⟩
  have hJ0 : DA.J I ω Z μ s0 := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [s0, Matching.empty, IsMatching]
  obtain ⟨hJ, hst⟩ := DA.run_J I ω Z μ hties hμ hdom (fuelDA n m) s0 hJ0
  set s := (daLog I ω Z (fuelDA n m) s0).2 with hsdef
  have hnone : daStep I ω Z s = none := by
    rcases hst with h | h
    · exact h
    · rcases h' : daStep I ω Z s with _ | ⟨e, s'⟩
      · rfl
      · exfalso
        have := (DA.step_J I ω Z μ hties hμ hdom hJ h').2
        have hb := DA.Φ_le s'
        unfold fuelDA at h
        omega
  have hall := (daStep_eq_none_iff I ω Z s).1 hnone
  have key : ∀ i, ∃ j₁, s.μ i = some j₁ ∧ V0 < vZ I ω Z i j₁ := by
    intro i
    obtain ⟨j₀, h0, hl⟩ := hlike i
    rcases hs : s.μ i with _ | j₁
    · exact absurd (hall i hs j₀ hl.1) (hJ.opt i j₀ h0)
    · refine ⟨j₁, rfl, ?_⟩
      have hle := hJ.top i j₁ hs j₀ hl.1 (hJ.opt i j₀ h0)
      have : vZ I ω Z i j₀ = ω.1 i j₀ := by simp [vZ, hl.1]
      rw [← hV0 i j₀]
      linarith [hl.2]
  show IsInterimStable I ω Z s.μ
  refine ⟨hJ.matching, hJ.matchedZ, ?_⟩
  rintro i j ⟨-, hb1, hb2⟩
  obtain ⟨j₁, h1, hv1⟩ := key i
  simp only [appVal, h1] at hb1
  have hb1' : vZ I ω Z i j₁ < vZ I ω Z i j := by exact_mod_cast hb1
  by_cases hz : (i, j) ∈ Z
  · by_cases hr : (i, j) ∈ s.rej
    · exact absurd (hJ.rejValid i j hr) (not_le.2 hb2)
    · exact absurd (hJ.top i j₁ h1 j hz hr) (not_le.2 hb1')
  · have : vZ I ω Z i j = V0 := by simp [vZ, hz, hV0]
    linarith
end InterviewSched

end IS_DA
open InterviewSched in
theorem solution {n m : ℕ} (I : Instance n m) (hI : I.ApplicantsExAnteEquiv) (ω : ValueTable n m)
    (hω : ∀ i j, 0 ≤ ω.1 i j ∧ 0 ≤ ω.2 j i) (Z : InterviewSet n m)
    (hties : NoRealizedTies I ω Z) (μ : Matching n m) (hμ : IsInterimStable I ω Z μ)
    (hlike : ∀ i, ∃ j, μ i = some j ∧ LikesApp I ω Z i j) :
    IsInterimStable I ω Z (daFromEmpty I ω Z (interviewedLists Z)) :=
  da_interviewed_stable I hI ω Z hties μ hμ hlike

