-- Prove2me | solution 1 for InterviewSched.lemma_38
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:51:27.038623+00:00
-- url     : https://prove2.me/submissions/aecb5177-85cf-42e5-b093-82833a01a4f2

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

open Classical MeasureTheory InterviewSched
open scoped ENNReal

variable {n m : ℕ} {I : Instance n m} {ω : ValueTable n m}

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

theorem solution {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hm : n + kLog n ≤ m + 1)
    (ω : ValueTable n m) (hD : Alg1HappyApplicants I ω (kLog n)) :
    (∀ (i : Fin n) (j : Fin m), (i, j) ∈ (alg1 I ω).Z → j.val < kLog n + i.val) ∧
      (∀ (i : Fin n) (j : Fin m), (i, j) ∈ (alg1 I ω).Z → j.val + 1 < n + kLog n) := by
  have inv (t : ℕ) : Stage (alg1Trace I ω t) (kLog n) := by
    induction t with
    | zero => exact initStage _
    | succ t ih =>
      unfold alg1Trace
      rw [stateAt]
      split
      · exact ih
      · rename_i e s' hs
        obtain ⟨hi, _⟩ := routed hs
        have hc := selected ih hi
        have he : kLog n ≤ unmatchedPositions (alg1Trace I ω t).μ := by omega
        exact (stepStage hI ih (hD t) he hs).1
  have h := (inv (fuel1 n m)).rank
  exact ⟨h, fun i j hij => by have := h i j hij; omega⟩
