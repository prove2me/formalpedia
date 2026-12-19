-- Prove2me | solution 1 for PosNegVotes.proposition_6_not_counterfactually_stable
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:22:55.367385+00:00
-- url     : https://prove2.me/submissions/bad44eeb-4404-468f-8111-4835af3df1e5

import Mathlib
import Definitions.hex_94.hex_cb.Def_PosNegVotes_TieBreaking
import Definitions.hex_67.hex_3a.Def_PosNegVotes_VetoDeletion

set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
open PosNegVotes Finset

private abbrev Cand := Fin 3
private abbrev Pop := Fin 2
private abbrev Item := Cand ⊕ Cand
private abbrev Ballot := Election Pop Cand

private def vote : Ballot := {
  k := 1
  A := fun i => if i = 0 then {1,2} else {0}
  D := fun i => if i = 0 then {0} else {1}
  disjoint_AD := by decide
  k_le_card := by decide
  voters_nonempty := by decide }

private def win (T : Finset Cand) : Finset Cand :=
  if 1 ∈ T then {2} else if 0 ∈ T then {1} else {0}

private def orderOK (a b : Item) : Prop := Election.TBPrecedes a b
private instance (a b : Item) : Decidable (orderOK a b) := by
  cases a <;> cases b <;> unfold orderOK <;> simp only [Election.TBPrecedes] <;> infer_instance

private instance (E : Ballot) (B : Finset Item) (y : Item) : Decidable (E.phragmenAvail B y) := by
  unfold Election.phragmenAvail; infer_instance

private def resets (E : Ballot) (x : ℕ → Item) (t : ℕ → ℕ) (y : Item) (j : ℕ) :=
  ∑ i ∈ E.posNegHolders y, ((range j).filter (fun h => i ∈ E.posNegHolders (x h))).fold max 0 t

private def certificate (E : Ballot) (W : Finset Cand) (r : ℕ) (x : ℕ → Item) (t : ℕ → ℕ) : Prop :=
  W = (bought x r).toLeft ∧ E.k ≤ W.card ∧
  ∀ j : Fin r, (if j.val = 0 then 0 else t (j.val-1)) ≤ t j ∧
    E.phragmenAvail (bought x j) (x j) ∧
    (E.posNegHolders (x j)).card * t j = resets E x t (x j) j + 1 ∧
    ∀ y : Item, E.phragmenAvail (bought x j) y →
      (E.posNegHolders y).card * t j ≤ resets E x t y j + 1 ∧
      ((E.posNegHolders y).card * t j = resets E x t y j + 1 → orderOK (x j) y)

private instance (E : Ballot) (W : Finset Cand) (r : ℕ) (x : ℕ → Item) (t : ℕ → ℕ) :
    Decidable (certificate E W r x t) := by unfold certificate; infer_instance

private lemma certified (E : Ballot) (W : Finset Cand) (r : ℕ) (x : ℕ → Item) (t : ℕ → ℕ)
    (hc : certificate E W r x t) : E.IsPhragmenTBOutcome W := by
  let u := fun j => (t j : ℝ)
  have hcast (F : Finset ℕ) : F.fold max 0 u = (F.fold max 0 t : ℕ) := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a F ha ih => rw [fold_insert ha, fold_insert ha, ih, Nat.cast_max]
  have pay (y : Item) (τ : ℝ) (j : ℕ) : money E.posNegHolders id x u y τ j =
      (E.posNegHolders y).card * τ - (resets E x t y j : ℝ) := by
    simp only [money, id_eq, lastReset, hcast, sum_sub_distrib, sum_const, nsmul_eq_mul, resets, Nat.cast_sum]
  have pay1 (y : Item) (j : ℕ) : money E.posNegHolders id x u y (u j) j = 1 ↔
      (E.posNegHolders y).card * t j = resets E x t y j + 1 := by
    rw [pay, sub_eq_iff_eq_add,add_comm (1 : ℝ)]; unfold u; norm_cast
  obtain ⟨hw,hk,hs⟩ := hc
  refine ⟨r,x,u,⟨?_,?_,?_,?_,?_⟩,?_,hw⟩
  · intro j hj
    have h : (if j = 0 then 0 else t (j-1)) ≤ t j := (hs ⟨j,hj⟩).1
    unfold prevTime u; by_cases he : j = 0 <;> simp only [he, if_true, if_false] at h ⊢ <;> exact_mod_cast h
  · intro j hj; exact (hs ⟨j,hj⟩).2.1
  · intro j hj; exact (pay1 _ _).mpr (hs ⟨j,hj⟩).2.2.1
  · intro j hj y hy
    have h : (E.posNegHolders y).card * t j ≤ resets E x t y j + 1 := ((hs ⟨j,hj⟩).2.2.2 y hy).1
    have h' : (E.posNegHolders y).card * u j ≤ (resets E x t y j : ℝ) + 1 := by unfold u; exact_mod_cast h
    constructor
    · rw [pay]; linarith
    · intro τ _ ht; rw [pay]
      by_cases h0 : (E.posNegHolders y).card = 0
      · rw [h0,Nat.cast_zero,zero_mul]; linarith [Nat.cast_nonneg (α := ℝ) (resets E x t y j)]
      · have hpos : (0 : ℝ) < (E.posNegHolders y).card := by exact_mod_cast Nat.pos_of_ne_zero h0
        linarith [mul_lt_mul_of_pos_left ht hpos]
  · intro y hy; exact False.elim ((not_lt.mpr (hw ▸ hk)) hy.2.2)
  · intro j hj y hy h; exact ((hs ⟨j,hj⟩).2.2.2 y hy).2 ((pay1 y j).mp h)

private lemma deterministic (E : Ballot) (W Z : Finset Cand)
    (hW : E.IsPhragmenTBOutcome W) (hZ : E.IsPhragmenTBOutcome Z) : W = Z := by
  obtain ⟨r,x,t,⟨ht,hx,hp,hm,he⟩,hb,rfl⟩ := hW
  obtain ⟨s,y,u,⟨hu,hy,hq,hn,hf⟩,hc,rfl⟩ := hZ
  let H := E.posNegHolders
  have inv (j : ℕ) (hj : j ≤ r) (hj' : j ≤ s) :
      bought x j = bought y j ∧ prevTime t j = prevTime u j ∧
        ∀ i, lastReset H x t i j = lastReset H y u i j := by
    induction j with
    | zero => simp [bought,prevTime,lastReset]
    | succ j ih =>
      obtain ⟨hB,hT,hL⟩ := ih (by omega) (by omega)
      have pay (a : Item) (τ : ℝ) : money H id x t a τ j = money H id y u a τ j := by
        simp only [money,hL]
      have ha := hx j hj
      have hd := hy j hj'
      rw [hB] at ha
      rw [← hB] at hd
      have hw : money H id y u (x j) (t j) j = 1 := (pay _ _).symm.trans (hp j hj)
      have hz : money H id x t (y j) (u j) j = 1 := (pay _ _).trans (hq j hj')
      have htu : t j = u j := by
        rcases lt_trichotomy (t j) (u j) with h | h | h
        · exact False.elim ((ne_of_lt ((hn j hj' _ ha).2 _ (hT ▸ ht j hj) h)) hw)
        · exact h
        · exact False.elim ((ne_of_lt ((hm j hj _ hd).2 _ (hT.symm ▸ hu j hj') h)) hz)
      rw [htu] at hw
      rw [← htu] at hz
      have h₁ := hb j hj _ hd hz
      have h₂ := hc j hj' _ ha hw
      have hxy : x j = y j := by
        generalize x j = a at h₁ h₂ ⊢
        generalize y j = b at h₁ h₂ ⊢
        cases a <;> cases b <;> simp [Election.TBPrecedes] at h₁ h₂ ⊢ <;> exact le_antisymm h₁ h₂
      refine ⟨by simp [bought,range_add_one,hxy,show (range j).image x = (range j).image y from hB],
        by simp [prevTime,htu], ?_⟩
      intro i
      have h := hL i
      unfold lastReset at h ⊢
      simp only [range_add_one,filter_insert,hxy]
      split
      · rw [fold_insert_idem,fold_insert_idem,htu,h]
      · exact h
  rcases lt_trichotomy r s with h | h | h
  · obtain ⟨hB,hT,hL⟩ := inv r le_rfl h.le
    have hpay : money H id x t (y r) (u r) r = 1 := by
      have h' : money H id y u (y r) (u r) r = 1 := hq r h
      simpa only [money,hL] using h'
    exact False.elim ((ne_of_lt (he _ (hB.symm ▸ hy r h) _ (hT.symm ▸ hu r h))) hpay)
  · subst s; rw [(inv r le_rfl le_rfl).1]
  · obtain ⟨hB,hT,hL⟩ := inv s h.le le_rfl
    have hpay : money H id y u (x s) (t s) s = 1 := by
      have h' : money H id x t (x s) (t s) s = 1 := hp s h
      simpa only [money,← hL] using h'
    exact False.elim ((ne_of_lt (hf _ (hB ▸ hx s h) _ (hT ▸ ht s h))) hpay)

private def ratScore (E : Ballot) (X : Finset Cand) : ℚ := ∑ i, harmonic (E.utility i X)

private def top (E : Ballot) (X : Finset Cand) : Prop := X.card ≤ E.k ∧
  ∀ Y : Finset Cand, Y.card ≤ E.k → X = Y ∨ ratScore E Y < ratScore E X ∨
    (ratScore E Y = ratScore E X ∧ X.sort (· ≤ ·) < Y.sort (· ≤ ·))

private instance (E : Ballot) (X : Finset Cand) : Decidable (top E X) := by unfold top; infer_instance

private lemma topOK (E : Ballot) (X : Finset Cand) (h : top E X) :
    E.IsPAVLexOutcome X ∧ ∀ Y, E.IsPAVLexOutcome Y → Y = X := by
  have score (Z : Finset Cand) : E.pavScore Z = (ratScore E Z : ℝ) := by
    simp [Election.pavScore,ratScore]
  have hwin : E.IsPAVOutcome X := by
    refine ⟨h.1, ?_⟩
    intro Y hy
    rw [score,score]; apply Rat.cast_le.mpr
    rcases h.2 Y hy with e | l | e
    · rw [e]
    · exact l.le
    · exact e.1.le
  have ord (Y : Finset Cand) (hy : E.IsPAVOutcome Y) : X = Y ∨ X.sort (· ≤ ·) < Y.sort (· ≤ ·) := by
    rcases h.2 Y hy.1 with e | l | e
    · exact Or.inl e
    · have h' := hy.2 X h.1; rw [score,score] at h'
      exact False.elim ((not_lt.mpr (Rat.cast_le.mp h')) l)
    · exact Or.inr e.2
  constructor
  · refine ⟨hwin, ?_⟩
    intro Y hy; unfold Election.LexLE
    rcases ord Y hy with h' | h'
    · rw [h']
    · exact h'.le
  · intro Y hy; exact ((ord Y hy.1).resolve_right (not_lt.mpr (hy.2 X hwin))).symm

private def lengthOf (T : Finset Cand) : ℕ :=
  if 0 ∈ T then (if 1 ∈ T then 3 else 2) else if 1 ∈ T then 2 else 1

private def itemAt (T : Finset Cand) (j : ℕ) : Item :=
  if 0 ∈ T then
    if j = 0 then .inr 0 else if 1 ∈ T then (if j = 1 then .inr 1 else .inl 2) else .inl 1
  else if 1 ∈ T then (if j = 0 then .inr 1 else .inl 2) else .inl 0

private def timeAt (T : Finset Cand) (j : ℕ) : ℕ :=
  if 0 ∈ T ∧ j+1 = lengthOf T then 2 else 1

private lemma instances : ∀ T : Finset Cand, top (vote.restrictVetoes T) (win T) ∧
    certificate (vote.restrictVetoes T) (win T) (lengthOf T) (itemAt T) (timeAt T) := by
  decide +kernel

private lemma unstable (R : Rule Pop Cand)
    (hr : ∀ T, R (vote.restrictVetoes T) = win T) (T : Finset Cand) :
    ¬ CounterfactuallyStableAt R vote T := by
  rintro ⟨hc,hm⟩
  by_cases h1 : 1 ∈ T
  · by_cases h0 : 0 ∈ T
    · have h := hm 0 h0 (by simp [hr,win,h1])
      simp [hr,win,h1] at h
    · have h := hm 1 h1 (by simp [hr,win,h1])
      simp [hr,win,h0] at h
  · by_cases h0 : 0 ∈ T
    · exact hc 1 h1 (by simp [hr,win,h0,h1])
    · exact hc 0 h0 (by simp [hr,win,h0,h1])

theorem solution :
    ∃ (n m : ℕ) (E : Election (Fin n) (Fin m)),
      (∀ T : Finset (Fin m),
        (∃ W, (E.restrictVetoes T).IsPAVLexOutcome W) ∧
          (∃ W, (E.restrictVetoes T).IsPhragmenTBOutcome W)) ∧
      ∀ R₁ R₂ : Rule (Fin n) (Fin m),
        (∀ T : Finset (Fin m), (E.restrictVetoes T).IsPAVLexOutcome (R₁ (E.restrictVetoes T))) →
        (∀ T : Finset (Fin m), (E.restrictVetoes T).IsPhragmenTBOutcome (R₂ (E.restrictVetoes T))) →
        ∀ T : Finset (Fin m), ¬ CounterfactuallyStableAt R₁ E T ∧ ¬ CounterfactuallyStableAt R₂ E T := by
  have hp (T : Finset Cand) := topOK _ _ (instances T).1
  have ht (T : Finset Cand) := certified _ _ _ _ _ (instances T).2
  refine ⟨2,3,vote,fun T => ⟨⟨win T,(hp T).1⟩, ⟨win T,ht T⟩⟩, ?_⟩
  intro R₁ R₂ h₁ h₂ T
  exact ⟨unstable R₁ (fun U => (hp U).2 _ (h₁ U)) T,
    unstable R₂ (fun U => deterministic _ _ _ (h₂ U) (ht U)) T⟩
