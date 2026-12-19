-- Prove2me | solution 1 for InterviewSched.corollary_24_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:51:10.048589+00:00
-- url     : https://prove2.me/submissions/a787dc94-24ec-4db8-9f41-0c3cd51e8cbb

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

open Classical MeasureTheory InterviewSched
open scoped ENNReal

variable {n m : ℕ} {I : Instance n m} {ω : ValueTable n m}

private theorem getStep {t : ℕ} {e : StepInfo n m} (he : alg1Info I ω t = some e) :
    step I ω (alg1Trace I ω (t - 1)) = some (e, alg1Trace I ω t) := by
  cases t with
  | zero => simp [alg1Info, iterInfo] at he
  | succ t =>
    simp only [alg1Info, iterInfo, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      Option.map_eq_some_iff] at he
    obtain ⟨⟨a, s⟩, hs, h⟩ := he
    change a = e at h
    subst a
    simp [alg1Trace, stateAt, hs]

private theorem bestSpec (I : Instance n m) (ω : ValueTable n m) (s : State n m)
    (i : Fin n) {j : Fin m} (hj : (i, j) ∉ s.rej) :
    ∃ b, pickPosition I ω s i = some b ∧ (i, b) ∉ s.rej ∧
      ∀ c, (i, c) ∉ s.rej → vZ I ω s.Z i c ≤ vZ I ω s.Z i b := by
  unfold pickPosition
  generalize hl : List.finRange m = l
  have hmem : ∀ c : Fin m, c ∈ l := by simp [← hl]
  clear hl
  let f := fun (best : Option (Fin m)) (j : Fin m) =>
        if (i, j) ∈ s.rej then best else match best with
        | none => some j
        | some b => if vZ I ω s.Z i b < vZ I ω s.Z i j ∨
            (vZ I ω s.Z i j = vZ I ω s.Z i b ∧ posVal I ω s.Z s.μ j < posVal I ω s.Z s.μ b)
          then some j else some b
  suffices h : (l.foldl f none = none ∧ ∀ c ∈ l, (i, c) ∈ s.rej) ∨
      ∃ b, l.foldl f none = some b ∧ (i, b) ∉ s.rej ∧
        ∀ c ∈ l, (i, c) ∉ s.rej → vZ I ω s.Z i c ≤ vZ I ω s.Z i b by
    rcases h with h | ⟨b, hb, hn, hmax⟩
    · exact (hj (h.2 j (hmem j))).elim
    · exact ⟨b, hb, hn, fun c => hmax c (hmem c)⟩
  clear hmem
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [f] at *
    rcases ih with ⟨he, h⟩ | ⟨b, hb, hn, hmax⟩
    · by_cases ha : (i, a) ∈ s.rej
      · left
        rw [if_pos ha, he]
        simp only [List.mem_append, List.mem_singleton]
        exact ⟨trivial, fun c hc => hc.elim (h c) fun heq => heq.symm ▸ ha⟩
      · right
        rw [if_neg ha]
        rw [he]
        refine ⟨a, rfl, ha, ?_⟩
        intro c hc hnr
        simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · exact (hnr (h _ hc)).elim
        · exact le_rfl
    · right
      rw [hb]
      by_cases ha : (i, a) ∈ s.rej
      · rw [if_pos ha]
        refine ⟨b, rfl, hn, ?_⟩
        intro c hc hnr
        simp only [List.mem_append, List.mem_singleton] at hc
        exact hmax _ (hc.resolve_right fun h => hnr (h.symm ▸ ha)) hnr
      · rw [if_neg ha]
        dsimp only
        split
        · rename_i h
          have hba : vZ I ω s.Z i b ≤ vZ I ω s.Z i a :=
            h.elim (fun h => h.le) (fun h => h.1.ge)
          refine ⟨a, rfl, ha, ?_⟩
          intro c hc hnr
          simp only [List.mem_append, List.mem_singleton] at hc
          rcases hc with hc | rfl
          · exact (hmax _ hc hnr).trans hba
          · exact le_rfl
        · rename_i h
          refine ⟨b, rfl, hn, ?_⟩
          intro c hc hnr
          simp only [List.mem_append, List.mem_singleton] at hc
          rcases hc with hc | rfl
          · exact hmax _ hc hnr
          · exact le_of_not_gt fun hlt => h (Or.inl hlt)

private theorem interviewSpec {s s' : State n m} {i : Fin n} {j : Fin m}
    (h : step I ω s = some (⟨i, j, Act.interview⟩, s')) :
    selectApplicant s = some i ∧ pickPosition I ω s i = some j ∧
    (i, j) ∉ s.Z ∧ posVal I ω s.Z s.μ j < (I.U j i : WithBot ℝ) ∧
    s' = { s with Z := insert (i, j) s.Z } := by
  unfold step at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h
  · rename_i hcond
    cases h
    exact ⟨by assumption, by assumption, hcond.1, by simpa [uZ, hcond.1] using hcond.2, rfl⟩
  · split at h
    · split at h <;> cases h
    · cases h

private theorem nextPick {s s' : State n m} {i : Fin n} {j : Fin m}
    (h : step I ω s = some (⟨i, j, Act.interview⟩, s'))
    (hl : LikesApp I ω s'.Z i j) :
    selectApplicant s' = some i ∧ pickPosition I ω s' i = some j ∧
    posVal I ω s'.Z s'.μ j < (I.U j i : WithBot ℝ) := by
  obtain ⟨hi, hj, hz, hp, rfl⟩ := interviewSpec h
  have ha : IsActive s i := by
    unfold selectApplicant at hi
    simpa using List.find?_some hi
  obtain ⟨c, hc⟩ := ha.2
  obtain ⟨b, hb, hn, hmax⟩ := bestSpec I ω s i hc
  have hbj := Option.some.inj (hb.symm.trans hj)
  subst j
  let s' : State n m := { s with Z := insert (i, b) s.Z }
  obtain ⟨d, hd, hd', hmax'⟩ := bestSpec I ω s' i (j := b) hn
  refine ⟨?_, ?_, ?_⟩
  · rw [← hi]
    unfold selectApplicant
    congr 1
  · suffices d = b by rw [this] at hd; exact hd
    by_contra hne
    have h1 := hmax d hd'
    have h2 := hmax' b hn
    simp [vZ, hz] at h1
    simp [vZ, s', hne] at h2
    exact (hl.2.not_ge (h2.trans h1))
  · dsimp only
    unfold posVal at hp ⊢
    cases hpart : partner s.μ b with
    | none => simp
    | some a =>
      have hm : s.μ a = some b := by
        unfold partner at hpart
        simpa using List.find?_some hpart
      have hne : a ≠ i := by rintro rfl; exact (by have := ha.1; simp [hm] at this)
      simpa [hpart, uZ, hne] using hp

private theorem accepted {s : State n m} {i : Fin n} {j : Fin m}
    (hi : selectApplicant s = some i) (hj : pickPosition I ω s i = some j)
    (hz : (i, j) ∈ s.Z) (hp : posVal I ω s.Z s.μ j < (uZ I ω s.Z j i : WithBot ℝ)) :
    (step I ω s).map Prod.fst = some ⟨i, j, Act.proposalAccepted⟩ := by
  simp [step, hi, hj, hz, hp.not_ge]

private theorem active {s : State n m} {i : Fin n} (hi : selectApplicant s = some i) :
    IsActive s i := by
  unfold selectApplicant at hi
  simpa using List.find?_some hi

private theorem routed {s s' : State n m} {e : StepInfo n m}
    (hs : step I ω s = some (e, s')) :
    selectApplicant s = some e.app ∧ pickPosition I ω s e.app = some e.pos := by
  unfold step at hs
  split at hs <;> try contradiction
  split at hs <;> try contradiction
  split at hs
  · cases hs; exact ⟨by assumption, by assumption⟩
  · split at hs <;> cases hs <;> exact ⟨by assumption, by assumption⟩

private noncomputable def score (I : Instance n m) (ω : ValueTable n m) (s : State n m)
    (i : Fin n) (j : Fin m) : ℝ ×ₗ ((WithBot ℝ)ᵒᵈ ×ₗ (Fin m)ᵒᵈ) :=
  toLex (vZ I ω s.Z i j, toLex (OrderDual.toDual (posVal I ω s.Z s.μ j), OrderDual.toDual j))

private theorem best {s : State n m} {i : Fin n} {j : Fin m} (hr : s.rej = ∅)
    (hj : pickPosition I ω s i = some j) (c : Fin m) : score I ω s i c ≤ score I ω s i j := by
  let f := fun (best : Option (Fin m)) (j : Fin m) =>
    match best with
    | none => some j
    | some b => if vZ I ω s.Z i b < vZ I ω s.Z i j ∨
          (vZ I ω s.Z i j = vZ I ω s.Z i b ∧ posVal I ω s.Z s.μ j < posVal I ω s.Z s.μ b)
        then some j else some b
  have hf : (List.finRange m).foldl f none = some j := by
    simp [pickPosition, hr] at hj
    exact hj
  suffices aux : ∀ l : List (Fin m), l.Pairwise (· < ·) → l.foldl f none = some j →
      j ∈ l ∧ ∀ d ∈ l, score I ω s i d ≤ score I ω s i j by
    exact (aux _ (List.sortedLT_finRange m).pairwise hf).2 c (by simp)
  clear hf hj c
  intro l
  induction l using List.reverseRecOn generalizing j with
  | nil => simp
  | append_singleton l a ih =>
    intro ho he
    obtain ⟨hl, _, hla⟩ := List.pairwise_append.mp ho
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at he
    cases hb : l.foldl f none with
    | none =>
      have hn : l = [] := by
        clear ih ho hl hla he
        induction l using List.reverseRecOn with
        | nil => rfl
        | append_singleton l d _ =>
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hb
          dsimp only [f] at hb
          split at hb <;> first | contradiction | split at hb <;> contradiction
      rw [hb] at he
      change some a = some j at he
      cases he
      simp [hn]
    | some b =>
      obtain ⟨hm, hx⟩ := ih hl hb
      have hba := hla b hm a (by simp)
      rw [hb] at he
      dsimp only [f] at he
      split at he
      · rename_i h
        cases he
        have hs : score I ω s i b ≤ score I ω s i a := by
          simp only [score, Prod.Lex.toLex_le_toLex]
          exact h.imp id fun h => ⟨h.1.symm, Or.inl h.2⟩
        refine ⟨by simp, fun d hd => ?_⟩
        simp only [List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · exact (hx _ hd).trans hs
        · exact le_rfl
      · rename_i h
        cases he
        refine ⟨by simp [hm], fun d hd => ?_⟩
        simp only [List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · exact hx _ hd
        · simp only [score, Prod.Lex.toLex_le_toLex]
          rcases (le_of_not_gt (fun hlt => h (Or.inl hlt))).lt_or_eq with hlt | heq
          · exact Or.inl hlt
          · right
            refine ⟨heq, ?_⟩
            rcases (le_of_not_gt (fun hlt => h (Or.inr ⟨heq, hlt⟩))).lt_or_eq with hlt | heqp
            · exact Or.inl hlt
            · exact Or.inr ⟨congrArg OrderDual.toDual heqp.symm, hba.le⟩

private def vacancies (μ : Matching n m) := Finset.univ.filter (fun j => partner μ j = none)

private theorem free_iff {μ : Matching n m} {j : Fin m} :
    partner μ j = none ↔ ∀ i, μ i ≠ some j := by
  simp [partner, List.find?_eq_none]

private theorem oneLess {s : State n m} {i : Fin n} {j : Fin m}
    (hi : s.μ i = none) (hj : partner s.μ j = none) :
    unmatchedPositions (acceptInto s.μ i j) + 1 = unmatchedPositions s.μ := by
  have h : vacancies (acceptInto s.μ i j) = (vacancies s.μ).erase j := by
    ext b
    simp only [vacancies, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, free_iff]
    constructor
    · intro ha
      have hb : b ≠ j := by rintro rfl; exact ha i (by simp [acceptInto])
      refine ⟨hb, fun a ha' => ha a ?_⟩
      have hne : a ≠ i := by rintro rfl; simp [hi] at ha'
      simp [acceptInto, hne, ha', hb]
    · rintro ⟨hb, h⟩ a
      by_cases ha : a = i <;> simp [acceptInto, ha, hb.symm, free_iff.mp hj a, h a]
  change (vacancies _).card + 1 = (vacancies _).card
  rw [h, Finset.card_erase_add_one (by simp [vacancies, hj])]

private structure Stage (s : State n m) (k : ℕ) : Prop where
  rej : s.rej = ∅
  suffixFree : ∀ i, s.μ i = none ↔ m ≤ i.val + unmatchedPositions s.μ
  rowFree : ∀ i j, s.μ i = none → (i, j) ∈ s.Z → partner s.μ j = none
  rowBound : ∀ i, appCount s.Z i ≤ k
  started : ∀ i j, (i, j) ∈ s.Z → i.val + unmatchedPositions s.μ ≤ m
  early : ∀ i j, (i, j) ∈ s.Z → i.val + k ≤ m
  rank : ∀ i j, (i, j) ∈ s.Z → j.val < k + i.val

private theorem initStage (k : ℕ) : Stage (State.empty : State n m) k := by
  constructor <;> simp [State.empty, appCount, Matching.empty, unmatchedPositions, free_iff]

private theorem selected {s : State n m} {i : Fin n} {k : ℕ} (h : Stage s k)
    (hi : selectApplicant s = some i) : i.val + unmatchedPositions s.μ = m := by
  have hu : unmatchedPositions s.μ ≤ m := by
    simpa [unmatchedPositions, vacancies] using (Finset.card_le_univ (vacancies s.μ))
  have hm := (h.suffixFree i).mp (active hi).1
  by_contra hne
  let a : Fin n := ⟨m - unmatchedPositions s.μ, by omega⟩
  have ha : a < i := by change m - _ < i.val; omega
  have ha' : IsActive s a := by
    obtain ⟨j, _⟩ := (active hi).2
    exact ⟨(h.suffixFree a).mpr (by dsimp [a]; omega), j, by simp [h.rej]⟩
  unfold selectApplicant at hi
  obtain ⟨_, q, hq, heq, hfirst⟩ := List.find?_eq_some_iff_getElem.mp hi
  have hqi : q = i.val := by simpa using congrArg Fin.val heq
  have hn := hfirst a.val (by omega)
  simp [ha'] at hn

private theorem freeCount {s : State n m} {i : Fin n} (A : Finset (Fin m))
    (h : ∀ b ∈ A, partner s.μ b = none → (i, b) ∈ s.Z) :
    A.card + unmatchedPositions s.μ ≤ appCount s.Z i + m := by
  let B := (Finset.univ : Finset (Fin m)) \ vacancies s.μ
  have hB : B.card + unmatchedPositions s.μ = m := by
    simpa [B, vacancies, unmatchedPositions] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (vacancies s.μ))
  have hc : (A \ B).card ≤ appCount s.Z i := by
    apply Finset.card_le_card_of_injOn (fun b => (i, b))
    · intro b hb
      obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp hb
      have hp : partner s.μ b = none := by simpa [B, vacancies] using hn
      exact Finset.mem_filter.mpr ⟨h _ ha hp, rfl⟩
    · intro a _ b _ hab
      exact (Prod.mk.inj hab).2
  have := Finset.card_le_card_sdiff_add_card (s := A) (t := B)
  omega

private theorem fresh {s : State n m} {i : Fin n} {j : Fin m} {k : ℕ}
    (hI : I.BilaterallyExAnteEquiv) (h : Stage s k)
    (hD : ∀ a, appCount s.Z a = k → ∃ b, LikesApp I ω s.Z a b)
    (hu : k ≤ unmatchedPositions s.μ) (hi : selectApplicant s = some i)
    (hj : pickPosition I ω s i = some j) (hz : (i, j) ∉ s.Z) :
    partner s.μ j = none ∧ appCount s.Z i < k ∧ j.val < k + i.val := by
  obtain ⟨v, hv⟩ := hI.1
  have hc : appCount s.Z i < k := by
    refine (h.rowBound i).lt_of_ne ?_
    intro he
    obtain ⟨b, hb, hl⟩ := hD i he
    have hs := best h.rej hj b
    rw [hv] at hl
    simp only [score, Prod.Lex.toLex_le_toLex, vZ, if_pos hb, if_neg hz, hv] at hs
    exact hs.elim (fun hlt => hl.asymm hlt) (fun heq => hl.ne' heq.1)
  have hx (b : Fin m) (hf : partner s.μ b = none) (hn : (i, b) ∉ s.Z) :
      partner s.μ j = none ∧ j ≤ b := by
    have hs := best h.rej hj b
    simp only [score, Prod.Lex.toLex_le_toLex, vZ, if_neg hn, if_neg hz, hv, lt_self_iff_false,
      false_or, true_and] at hs
    change posVal I ω s.Z s.μ j < posVal I ω s.Z s.μ b ∨
      posVal I ω s.Z s.μ b = posVal I ω s.Z s.μ j ∧ j ≤ b at hs
    cases hp : partner s.μ j <;> simp [posVal, hf, hp] at hs ⊢
    exact hs
  have hfree : partner s.μ j = none := by
    by_contra hn
    have hb := freeCount (s := s) (i := i) Finset.univ fun b _ hf =>
      Classical.byContradiction fun hnb => hn (hx b hf hnb).1
    simp only [Finset.card_univ, Fintype.card_fin] at hb
    omega
  have hb := freeCount (s := s) (i := i) (Finset.Iio j) fun b hbj hf =>
    Classical.byContradiction fun hnb => (Finset.mem_Iio.mp hbj).not_ge (hx b hf hnb).2
  rw [Fin.card_Iio] at hb
  have := selected h hi
  exact ⟨hfree, hc, by omega⟩

private theorem stepStage {s s' : State n m} {e : StepInfo n m} {k : ℕ}
    (hI : I.BilaterallyExAnteEquiv) (h : Stage s k)
    (hD : ∀ a, appCount s.Z a = k → ∃ b, LikesApp I ω s.Z a b)
    (hu : k ≤ unmatchedPositions s.μ) (hs : step I ω s = some (e, s')) :
    Stage s' k ∧ partner s.μ e.pos = none ∧
      unmatchedPositions s.μ ≤ unmatchedPositions s'.μ + 1 ∧
      s.Z.card + unmatchedPositions s'.μ + 1 = s'.Z.card + unmatchedPositions s.μ ∧
      ∀ a b, s.μ a = some b → s'.μ a = some b := by
  unfold step at hs
  split at hs <;> try contradiction
  rename_i i hi
  split at hs <;> try contradiction
  rename_i j hj
  have hi' := (active hi).1
  have he := selected h hi
  by_cases hz : (i, j) ∈ s.Z
  · have hf := h.rowFree _ _ hi' hz
    have hp : posVal I ω s.Z s.μ j < (uZ I ω s.Z j i : WithBot ℝ) := by simp [posVal, hf]
    simp only [hz, not_true_eq_false, false_and, ↓reduceIte, hp.not_ge, hf] at hs
    cases hs
    have hc := oneLess (s := s) hi' hf
    have ht (a : Fin n) (ha : a ≠ i) : acceptInto s.μ i j a = s.μ a := by
      simp [acceptInto, ha, free_iff.mp hf a]
    refine ⟨?_, hf, hc.ge, ?_, ?_⟩
    · constructor
      · exact h.rej
      · intro a
        dsimp only
        by_cases ha : a = i
        · subst a; simp [acceptInto]; omega
        · rw [ht _ ha, h.suffixFree]
          have : a.val ≠ i.val := fun heq => ha (Fin.ext heq)
          omega
      · intro a b hu' hz'
        dsimp only at hu' hz'
        by_cases ha : a = i
        · subst a; simp [acceptInto] at hu'
        rw [ht _ ha, h.suffixFree] at hu'
        have := h.started a b hz'
        omega
      · exact h.rowBound
      · intro a b hab; dsimp only; have := h.started a b hab; omega
      · exact h.early
      · exact h.rank
    · dsimp only; omega
    · intro a b ha
      have hai : a ≠ i := by rintro rfl; simp [ha] at hi'
      exact (ht _ hai).trans ha
  · obtain ⟨hf, hc, hr⟩ := fresh hI h hD hu hi hj hz
    have hp : posVal I ω s.Z s.μ j < (uZ I ω s.Z j i : WithBot ℝ) := by simp [posVal, hf]
    rw [if_pos ⟨hz, hp⟩] at hs
    cases hs
    refine ⟨?_, hf, Nat.le_succ _, ?_, fun _ _ ha => ha⟩
    · constructor
      · exact h.rej
      · exact h.suffixFree
      · intro a b ha hab
        rcases Finset.mem_insert.mp hab with hab | hab
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab; exact hf
        · exact h.rowFree _ _ ha hab
      · intro a
        by_cases ha : i = a
        · subst a
          simp only [appCount, Finset.filter_insert, ↓reduceIte]
          rw [Finset.card_insert_of_notMem (by simp [hz])]
          exact hc
        · simpa [appCount, Finset.filter_insert, ha] using h.rowBound a
      · intro a b hab
        rcases Finset.mem_insert.mp hab with hab | hab
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab; exact he.le
        · exact h.started _ _ hab
      · intro a b hab
        rcases Finset.mem_insert.mp hab with hab | hab
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab; omega
        · exact h.early _ _ hab
      · intro a b hab
        rcases Finset.mem_insert.mp hab with hab | hab
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab; exact hr
        · exact h.rank _ _ hab
    · dsimp only; rw [Finset.card_insert_of_notMem hz]; omega

private theorem earlier {a b : ℕ} {t₀ : Option ℕ} (h : BeforeT0 t₀ b) (hab : a ≤ b) :
    BeforeT0 t₀ a := fun t ht => lt_of_le_of_lt hab (h t ht)

private theorem stopped {a b : ℕ} (h : step I ω (alg1Trace I ω a) = none) (hab : a ≤ b) :
    step I ω (alg1Trace I ω b) = none := by
  induction b, hab using Nat.le_induction with
  | base => exact h
  | succ b _ ih =>
    unfold alg1Trace at ih ⊢
    rw [stateAt, ih]
    exact ih

private theorem noHit {t k : ℕ} (h : BeforeT0 (alg1T0 I ω k) (t + 1))
    (hl : step I ω (alg1Trace I ω t) ≠ none) (ht : t ≤ fuel1 n m) :
    unmatchedPositions (alg1Trace I ω t).μ ≠ k - 1 := by
  have hle : t ≤ numIters I ω State.empty := by
    unfold numIters
    cases hn : (List.range (fuel1 n m + 1)).find?
        (fun q => (step I ω (stateAt I ω State.empty q)).isNone) with
    | none => exact Nat.le_succ_of_le ht
    | some q =>
      have hs := List.find?_some hn
      simp only [Option.isNone_iff_eq_none] at hs
      change t ≤ q
      exact le_of_not_gt fun hlt => hl (stopped hs hlt.le)
  intro hu
  let p := fun q => decide (unmatchedPositions (alg1Trace I ω q).μ = k - 1)
  let l := List.range (numIters I ω State.empty + 1)
  have ht' : t ∈ l := List.mem_range.mpr (by omega)
  have hp : p t = true := by simp [p, hu]
  cases he : l.find? p with
  | none => exact (List.find?_eq_none.mp he t ht') hp
  | some q =>
    have htq := h (q + 1) (by unfold alg1T0 transition; exact congrArg (Option.map (· + 1)) he)
    obtain ⟨_, r, hr, heq, hfirst⟩ := List.find?_eq_some_iff_getElem.mp he
    have hrq : r = q := by simpa [l] using heq
    have hn := hfirst t (by omega)
    simp [l, hp] at hn

private theorem stageTrace {k : ℕ} (hI : I.BilaterallyExAnteEquiv) (hkm : k ≤ m + 1)
    (hD : Alg1HappyApplicants I ω k) (t : ℕ) (ht : BeforeT0 (alg1T0 I ω k) t) :
    Stage (alg1Trace I ω t) k ∧ k ≤ unmatchedPositions (alg1Trace I ω t).μ + 1 ∧
      (step I ω (alg1Trace I ω t) ≠ none →
        t + unmatchedPositions (alg1Trace I ω t).μ ≤ (alg1Trace I ω t).Z.card + m) := by
  induction t with
  | zero =>
    refine ⟨initStage _, ?_⟩
    simp [alg1Trace, stateAt, State.empty, unmatchedPositions, free_iff, Matching.empty, hkm]
  | succ t ih =>
    obtain ⟨h, hu, hc⟩ := ih (earlier ht (by omega))
    cases hs : step I ω (alg1Trace I ω t) with
    | none =>
      have he : alg1Trace I ω (t + 1) = alg1Trace I ω t := by
        unfold alg1Trace at *
        rw [stateAt, hs]
      rw [he]
      exact ⟨h, hu, fun hn => (hn hs).elim⟩
    | some pair =>
      obtain ⟨e, s⟩ := pair
      have hn : step I ω (alg1Trace I ω t) ≠ none := by rw [hs]; simp
      have hcard := hc hn
      have hf : t ≤ fuel1 n m := by
        have hb := Finset.card_le_univ (alg1Trace I ω t).Z
        simp only [Fintype.card_prod, Fintype.card_fin] at hb
        unfold fuel1; rw [Nat.mul_assoc]; omega
      have hh := noHit ht hn hf
      have he : alg1Trace I ω (t + 1) = s := by
        unfold alg1Trace at *
        rw [stateAt, hs]
      obtain ⟨hv, _, hle, hcount, _⟩ := stepStage hI h (hD t) (by omega) hs
      rw [he]
      exact ⟨hv, by omega, fun _ => by omega⟩

private theorem beforeStep {k t : ℕ} {e : StepInfo n m} (hI : I.BilaterallyExAnteEquiv)
    (hkm : k ≤ m + 1) (hD : Alg1HappyApplicants I ω k)
    (ht : BeforeT0 (alg1T0 I ω k) t) (he : alg1Info I ω t = some e) :
    partner (alg1Trace I ω (t - 1)).μ e.pos = none ∧
    ∀ a b, (alg1Trace I ω (t - 1)).μ a = some b → (alg1Trace I ω t).μ a = some b := by
  cases t with
  | zero => simp [alg1Info, iterInfo] at he
  | succ t =>
    have hs := getStep he
    simp only [Nat.add_sub_cancel] at hs ⊢
    obtain ⟨h, hu, hc⟩ := stageTrace hI hkm hD t (earlier ht (by omega))
    have hn : step I ω (alg1Trace I ω t) ≠ none := by rw [hs]; simp
    have hh := noHit ht hn (by
      have hb := Finset.card_le_univ (alg1Trace I ω t).Z
      simp only [Fintype.card_prod, Fintype.card_fin] at hb
      have := hc hn
      unfold fuel1; rw [Nat.mul_assoc]; omega)
    obtain ⟨_, hp, _, _, hm⟩ := stepStage hI h (hD t) (by omega) hs
    exact ⟨hp, hm⟩

theorem solution {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m) (k : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ m + 1) (ω : ValueTable n m) (hD : Alg1HappyApplicants I ω k)
    (t : ℕ) (i : Fin n) (j : Fin m) (ht : Alg1InterviewAt I ω t i j)
    (hbefore : BeforeT0 (alg1T0 I ω k) t) (hlike : LikesApp I ω (alg1Trace I ω t).Z i j)
    (hfirst : ∀ t' < t, ∀ j' : Fin m, Alg1InterviewAt I ω t' i j' →
      ¬ LikesApp I ω (alg1Trace I ω t').Z i j') :
    alg1Info I ω (t + 1) = some ⟨i, j, Act.proposalAccepted⟩ ∧
      ∀ s, t + 1 ≤ s → BeforeT0 (alg1T0 I ω k) s → (alg1Trace I ω s).μ i = some j := by
  have hf := (beforeStep hI hkm hD hbefore ht).1
  have hstep := getStep ht
  obtain ⟨hi, hj, _⟩ := nextPick hstep hlike
  have hfree : partner (alg1Trace I ω t).μ j = none := by
    obtain ⟨_, _, _, _, hs⟩ := interviewSpec hstep
    rw [hs]
    exact hf
  have hacc : alg1Info I ω (t + 1) = some ⟨i, j, Act.proposalAccepted⟩ := by
    simp only [alg1Info, iterInfo, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    apply accepted hi hj hlike.1
    simp [posVal, hfree]
  refine ⟨hacc, ?_⟩
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    intro _
    unfold alg1Trace
    rw [stateAt]
    change (match step I ω (alg1Trace I ω t) with
      | none => alg1Trace I ω t
      | some (_, s') => s').μ i = some j
    have hp : posVal I ω (alg1Trace I ω t).Z (alg1Trace I ω t).μ j <
        (uZ I ω (alg1Trace I ω t).Z j i : WithBot ℝ) := by simp [posVal, hfree]
    simp [step, hi, hj, hlike.1, hp.not_ge, acceptInto]
  | succ s _ ih =>
    intro hb
    have hm := ih (earlier hb (by omega))
    cases h : step I ω (alg1Trace I ω s) with
    | none =>
      unfold alg1Trace at h ⊢
      rw [stateAt, h]
      exact hm
    | some p =>
      obtain ⟨e, s'⟩ := p
      have he : alg1Info I ω (s + 1) = some e := by
        unfold alg1Trace at h
        simp [alg1Info, iterInfo, h]
      exact (beforeStep hI hkm hD hb he).2 i j hm
