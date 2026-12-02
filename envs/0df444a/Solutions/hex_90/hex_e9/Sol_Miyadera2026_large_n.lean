-- Prove2me | solution 1 for Miyadera2026.large_n
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T17:41:36.290276+00:00
-- url     : https://prove2.me/submissions/9a921e6b-8df6-445e-a846-12ae1b380ebb

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Theorems.hex_00.hex_19.Thm_Miyadera2026_H_exists
import Theorems.hex_83.hex_43.Thm_Miyadera2026_D_via_H
import Theorems.hex_57.hex_23.Thm_Miyadera2026_W_sign
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Choose.Sum

namespace Miyadera2026.SmallNPolynomial

open Finset

abbrev Word (n : ℕ) := Fin n → Bool

/-- The number of true entries, written as a sum to make concatenation additive. -/
def trueCount {n : ℕ} (w : Word n) : ℕ := ∑ j, if w j then 1 else 0

theorem trueCount_eq_card {n : ℕ} (w : Word n) :
    trueCount w = (univ.filter (fun j => w j = true)).card := by
  simp [trueCount]

private theorem trueCount_snoc {n : ℕ} (w : Word n) (b : Bool) :
    trueCount (Fin.snoc w b) = trueCount w + (if b then 1 else 0) := by
  unfold trueCount
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- The entry at distance `d` from the last entry exists and is `b`. -/
def endAt {n : ℕ} (w : Word n) (d : ℕ) (b : Bool) : Prop :=
  ∃ j : Fin n, j.val + d + 1 = n ∧ w j = b

instance {n : ℕ} (w : Word n) (d : ℕ) (b : Bool) : Decidable (endAt w d b) := by
  unfold endAt
  infer_instance

abbrev lastIs {n : ℕ} (w : Word n) (b : Bool) : Prop := endAt w 0 b
abbrev lastPair {n : ℕ} (w : Word n) (b : Bool) : Prop := lastIs w b ∧ endAt w 1 b

/-- A nonempty word whose final run consists of one copy of `b`. -/
def endOne {n : ℕ} (w : Word n) (b : Bool) : Prop := lastIs w b ∧ ¬ lastPair w b

instance {n : ℕ} (w : Word n) (b : Bool) : Decidable (endOne w b) := by
  unfold endOne
  infer_instance

private theorem endAt_snoc_zero {n : ℕ} (w : Word n) (a b : Bool) :
    lastIs (Fin.snoc w a) b ↔ a = b := by
  constructor
  · rintro ⟨j, hj, h⟩
    have : j = Fin.last n := Fin.ext (by change j.val = n; omega)
    simpa [this] using h
  · intro h
    exact ⟨Fin.last n, by simp, by simpa using h⟩

private theorem endAt_snoc_succ {n : ℕ} (w : Word n) (a b : Bool) (d : ℕ) :
    endAt (Fin.snoc w a) (d + 1) b ↔ endAt w d b := by
  constructor
  · rintro ⟨j, hj, h⟩
    let k : Fin n := ⟨j.val, by omega⟩
    have hk : k.castSucc = j := rfl
    exact ⟨k, by dsimp [k]; omega, by simpa only [← hk, Fin.snoc_castSucc] using h⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨j.castSucc, by simp only [Fin.val_castSucc]; omega, by simpa using h⟩

private theorem admissible_iff {n : ℕ} (w : Word n) :
    IsAdmissible w ↔ ∀ (k : ℕ) (h : k + 2 < n) (b : Bool),
      ¬ (w ⟨k, by omega⟩ = b ∧ w ⟨k + 1, by omega⟩ = b ∧ w ⟨k + 2, h⟩ = b) := by
  constructor
  · intro hw k h b ⟨h₀, h₁, h₂⟩
    exact hw ⟨k, by omega⟩ h ⟨h₀.trans h₁.symm, h₁.trans h₂.symm⟩
  · intro hw j h ⟨h₀, h₁⟩
    exact hw j.val h _ ⟨h₀.trans h₁, h₁, rfl⟩

private theorem snoc_at {n k : ℕ} (w : Word n) (b : Bool) (h : k < n) :
    @Fin.snoc n (fun _ => Bool) w b ⟨k, by omega⟩ = w ⟨k, h⟩ := by
  change @Fin.snoc n (fun _ => Bool) w b (Fin.castSucc ⟨k, h⟩) = w ⟨k, h⟩
  simp only [Fin.snoc_castSucc]

private theorem admissible_snoc {n : ℕ} (w : Word n) (b : Bool) :
    IsAdmissible (Fin.snoc w b) ↔ IsAdmissible w ∧ ¬ lastPair w b := by
  simp only [admissible_iff]
  constructor
  · intro hw
    refine ⟨fun k hk c => ?_, ?_⟩
    · simpa only [snoc_at w b (show k < n by omega),
        snoc_at w b (show k + 1 < n by omega), snoc_at w b hk] using
        hw k (by omega) c
    · rintro ⟨⟨j, hj, hjb⟩, ⟨k, hk, hkb⟩⟩
      have h₁ : (⟨k.val + 1, by omega⟩ : Fin n) = j := Fin.ext (by change k.val + 1 = j.val; omega)
      have h₂ : (⟨k.val + 2, by omega⟩ : Fin (n + 1)) = Fin.last n :=
        Fin.ext (by change k.val + 2 = n; omega)
      apply hw k.val (by omega) b
      rw [h₂, Fin.snoc_last, snoc_at w b k.isLt,
        snoc_at w b (show k.val + 1 < n by omega), h₁]
      exact ⟨hkb, hjb, rfl⟩
  · rintro ⟨hw, hend⟩ k hk c hbad
    rw [snoc_at w b (show k < n by omega), snoc_at w b (show k + 1 < n by omega)] at hbad
    by_cases hlt : k + 2 < n
    · rw [snoc_at w b hlt] at hbad
      exact hw k hlt c hbad
    · have h₂ : (⟨k + 2, hk⟩ : Fin (n + 1)) = Fin.last n :=
        Fin.ext (by change k + 2 = n; omega)
      rw [h₂, Fin.snoc_last] at hbad
      obtain ⟨h₀, h₁, rfl⟩ := hbad
      exact hend ⟨⟨⟨k + 1, by omega⟩, by change k + 1 + 0 + 1 = n; omega, h₁⟩,
        ⟨⟨k, by omega⟩, by change k + 1 + 1 = n; omega, h₀⟩⟩

private theorem not_lastIs {n : ℕ} (w : Word n) (b : Bool) :
    ¬ lastIs w b ↔ n = 0 ∨ lastIs w (!b) := by
  constructor
  · intro h
    by_cases hn : n = 0
    · exact Or.inl hn
    · let j : Fin n := ⟨n - 1, by omega⟩
      have hj : j.val + 0 + 1 = n := by dsimp [j]; omega
      have hne : w j ≠ b := fun hb => h ⟨j, hj, hb⟩
      exact Or.inr ⟨j, hj, by cases hval : w j <;> cases b <;> simp_all⟩
  · rintro (rfl | ⟨j, hj, hb⟩) ⟨k, hk, hkb⟩
    · exact Fin.elim0 k
    · have : j = k := Fin.ext (by omega)
      subst k
      cases b <;> simp_all

private theorem lastIs_split {n : ℕ} (w : Word n) (b : Bool) :
    lastIs w b ↔ endOne w b ∨ lastPair w b := by
  constructor
  · intro h
    by_cases hp : lastPair w b
    · exact Or.inr hp
    · exact Or.inl ⟨h, hp⟩
  · rintro (h | h) <;> exact h.1

private theorem sum_snoc {R : Type*} [AddCommMonoid R] {n : ℕ} (f : Word (n + 1) → R) :
    (∑ w, f w) = ∑ b : Bool, ∑ w : Word n, f (Fin.snoc w b) := by
  calc
    (∑ w, f w) = ∑ p : Bool × Word n, f (Fin.snoc p.2 p.1) := by
      exact (Fintype.sum_equiv (Fin.snocEquiv fun _ : Fin (n + 1) => Bool) _ f fun _ => rfl).symm
    _ = _ := Fintype.sum_prod_type _

private theorem sum_bool {R : Type*} [AddCommMonoid R] (f : Bool → R) :
    (∑ b, f b) = f false + f true := by
  have h : (univ : Finset Bool) = {false, true} := by decide
  rw [h]
  simp

section Weights

variable {R : Type*} [CommSemiring R]

/-- The weight of admissible words satisfying `P`. -/
def weighted (X : R) {n : ℕ} (P : Word n → Prop) [DecidablePred P] : R :=
  ∑ w : Word n, if IsAdmissible w ∧ P w then X ^ trueCount w else 0

private theorem weighted_congr (X : R) {n : ℕ} (P Q : Word n → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ w, IsAdmissible w → (P w ↔ Q w)) :
    weighted X P = weighted X Q := by
  unfold weighted
  apply sum_congr rfl
  intro w _
  by_cases hw : IsAdmissible w <;> simp [hw, h w]

/-- The weight of words ending in `b`, including the empty word. -/
def sideA (X : R) (n : ℕ) (b : Bool) : R := weighted X (fun w : Word n => ¬ lastIs w (!b))

/-- The weight of words ending in a run of exactly one `b`. -/
def sideB (X : R) (n : ℕ) (b : Bool) : R := weighted X (fun w : Word n => endOne w b)

/-- The weight of words ending in two copies of `b`. -/
def sideC (X : R) (n : ℕ) (b : Bool) : R := weighted X (fun w : Word n => lastPair w b)

private theorem sideA_split (X : R) (n : ℕ) (b : Bool) :
    sideA X n b = (if n = 0 then 1 else 0) + sideB X n b + sideC X n b := by
  cases n with
  | zero =>
    have h : ∀ w : Word 0, IsAdmissible w := fun _ j => Fin.elim0 j
    have he (w : Word 0) (a : Bool) : ¬ lastIs w a := fun ⟨j, _, _⟩ => Fin.elim0 j
    simp [sideA, sideB, sideC, weighted, h, he, trueCount, endOne, show
      ∀ (w : Word 0) (a : Bool), ¬ lastPair w a from fun w a hp => he w a hp.1]
  | succ n =>
    simp only [sideA, sideB, sideC, weighted, Nat.succ_ne_zero, if_false, zero_add, ← sum_add_distrib]
    apply sum_congr rfl
    intro w _
    by_cases hw : IsAdmissible w
    · simp only [not_lastIs, Nat.succ_ne_zero, false_or, Bool.not_not, hw, true_and]
      by_cases h : lastPair w b
      · simp [endOne, h]
      · simp [endOne, h]
    · simp [hw]

private theorem lastPair_snoc {n : ℕ} (w : Word n) (a b : Bool) :
    lastPair (Fin.snoc w a) b ↔ a = b ∧ lastIs w b := by
  change (lastIs (Fin.snoc w a) b ∧ endAt (Fin.snoc w a) (0 + 1) b) ↔ _
  rw [endAt_snoc_zero, endAt_snoc_succ]

private theorem endOne_snoc {n : ℕ} (w : Word n) (a b : Bool) :
    endOne (Fin.snoc w a) b ↔ a = b ∧ ¬ lastIs w b := by
  simp only [endOne, endAt_snoc_zero, lastPair_snoc]
  tauto

private theorem weighted_append (X : R) {n : ℕ} (b : Bool)
    (P : Word (n + 1) → Prop) (Q : Word n → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ w a, (IsAdmissible (Fin.snoc w a) ∧ P (Fin.snoc w a)) ↔
      a = b ∧ IsAdmissible w ∧ Q w) :
    weighted X P = (if b then X else 1) * weighted X Q := by
  unfold weighted
  rw [sum_snoc, sum_bool, mul_sum]
  simp only [h, trueCount_snoc]
  cases b <;> simp only [Bool.false_eq_true, Bool.true_eq_false, if_true, if_false, false_and,
    sum_const_zero, add_zero, zero_add, true_and, one_mul, pow_succ]
  all_goals
    apply sum_congr rfl
    intro w _
    by_cases hq : IsAdmissible w ∧ Q w <;> simp [hq, mul_comm]

private theorem sideB_step (X : R) (n : ℕ) (b : Bool) :
    sideB X (n + 1) b = (if b then X else 1) * sideA X n (!b) := by
  apply weighted_append
  intro w a
  simp only [endOne_snoc, admissible_snoc, Bool.not_not]
  exact ⟨fun h => ⟨h.2.1, h.1.1, h.2.2⟩,
    fun ⟨rfl, hw, hb⟩ => ⟨⟨hw, fun hp => hb hp.1⟩, rfl, hb⟩⟩

private theorem sideC_step (X : R) (n : ℕ) (b : Bool) :
    sideC X (n + 1) b = (if b then X else 1) * sideB X n b := by
  apply weighted_append
  intro w a
  simp only [lastPair_snoc, admissible_snoc, endOne]
  exact ⟨fun h => ⟨h.2.1, h.1.1, h.2.2, h.2.1 ▸ h.1.2⟩,
    fun ⟨rfl, hw, hb, hp⟩ => ⟨⟨hw, hp⟩, rfl, hb⟩⟩

/-- The four final-run states, ordered by final bit and run length. -/
structure RunWeights (R : Type*) where
  falseOne : R
  falseTwo : R
  trueOne : R
  trueTwo : R

/-- Append either bit. The empty word seeds the one-letter states. -/
def runWeights (X : R) : ℕ → RunWeights R
  | 0 => ⟨0, 0, 0, 0⟩
  | n + 1 =>
    let s := runWeights X n
    let empty : R := if n = 0 then 1 else 0
    ⟨empty + s.trueOne + s.trueTwo, s.falseOne,
      X * (empty + s.falseOne + s.falseTwo), X * s.trueOne⟩

theorem runWeights_spec (X : R) (n : ℕ) :
    runWeights X n = ⟨sideB X n false, sideC X n false, sideB X n true, sideC X n true⟩ := by
  induction n with
  | zero =>
    have he (w : Word 0) (b : Bool) : ¬ lastIs w b := fun ⟨j, _, _⟩ => Fin.elim0 j
    simp [runWeights, sideB, sideC, weighted, he, endOne]
  | succ n ih =>
    simp only [runWeights, ih, sideB_step, sideC_step, sideA_split, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, if_false, if_true, one_mul]

/-- The weight of the empty word or words ending in false. -/
def A (X : R) (n : ℕ) : R :=
  (if n = 0 then 1 else 0) + (runWeights X n).falseOne + (runWeights X n).falseTwo

/-- The weight of words ending in exactly one true. -/
def B (X : R) (n : ℕ) : R := (runWeights X n).trueOne

theorem A_spec (X : R) (n : ℕ) : A X n = sideA X n false := by
  simp [A, runWeights_spec, sideA_split]

theorem B_spec (X : R) (n : ℕ) : B X n = sideB X n true := by
  simp [B, runWeights_spec]

end Weights

/-- Join the two halves and a marked bit. The right half is stored in reverse order. -/
private def join {L M : ℕ} (l : Word L) (b : Bool) (r : Word M) : Word (L + 1 + M) :=
  Fin.append (Fin.snoc l b) (fun j => r j.rev)

private theorem join_left {L M k : ℕ} (l : Word L) (b : Bool) (r : Word M) (hk : k < L) :
    join l b r ⟨k, by omega⟩ = l ⟨k, hk⟩ := by
  let j : Fin L := ⟨k, hk⟩
  change join l b r (j.castSucc.castAdd M) = l j
  simp [join]

private theorem join_middle {L M : ℕ} (l : Word L) (b : Bool) (r : Word M) :
    join l b r ⟨L, by omega⟩ = b := by
  change join l b r ((Fin.last L).castAdd M) = b
  simp [join]

private theorem join_right {L M k : ℕ} (l : Word L) (b : Bool) (r : Word M)
    (hk : L < k) (hk' : k < L + 1 + M) :
    join l b r ⟨k, hk'⟩ = r ⟨L + M - k, by omega⟩ := by
  let j : Fin M := ⟨k - (L + 1), by omega⟩
  have hj : j.natAdd (L + 1) = (⟨k, hk'⟩ : Fin (L + 1 + M)) := by
    apply Fin.ext
    change L + 1 + (k - (L + 1)) = k
    omega
  rw [← hj, join, Fin.append_right]
  congr 1
  apply Fin.ext
  simp only [Fin.val_rev, j]
  omega

private theorem endAt_value {n k d : ℕ} (w : Word n) (b : Bool) (hk : k + d + 1 = n) :
    endAt w d b ↔ w ⟨k, by omega⟩ = b := by
  constructor
  · rintro ⟨j, hj, hb⟩
    have he : j = (⟨k, by omega⟩ : Fin n) := Fin.ext (by change j.val = k; omega)
    simpa only [he] using hb
  · intro h
    exact ⟨⟨k, by omega⟩, hk, h⟩

private theorem join_left_endAt {L M k d : ℕ} (l : Word L) (b c : Bool) (r : Word M)
    (hk : k + d + 1 = L) :
    join l b r ⟨k, by omega⟩ = c ↔ endAt l d c := by
  rw [join_left l b r (show k < L by omega), endAt_value l c hk]

private theorem join_right_endAt {L M k d : ℕ} (l : Word L) (b c : Bool) (r : Word M)
    (hk : k = L + d + 1) (hk' : k < L + 1 + M) :
    join l b r ⟨k, hk'⟩ = c ↔ endAt r d c := by
  rw [join_right l b r (by omega) hk', endAt_value r c (show L + M - k + d + 1 = M by omega)]

/-- The only new forbidden triples are the ones containing the marked true entry. -/
private theorem admissible_join {L M : ℕ} (l : Word L) (r : Word M) :
    IsAdmissible (join l true r) ↔
      IsAdmissible l ∧ IsAdmissible r ∧ ¬ lastPair l true ∧ ¬ lastPair r true ∧
        ¬ (lastIs l true ∧ lastIs r true) := by
  simp only [admissible_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k hk b hbad
      exact h k (by omega) b (by
        simpa only [join_left l true r (show k < L by omega),
          join_left l true r (show k + 1 < L by omega), join_left l true r hk] using hbad)
    · intro k hk b ⟨h₀, h₁, h₂⟩
      let j := L + M - (k + 2)
      have hj : L < j := by dsimp [j]; omega
      have hu : j + 2 < L + 1 + M := by dsimp [j]; omega
      have eq₀ : L + M - j = k + 2 := by dsimp [j]; omega
      have eq₁ : L + M - (j + 1) = k + 1 := by dsimp [j]; omega
      have eq₂ : L + M - (j + 2) = k := by dsimp [j]; omega
      apply h j hu b
      rw [join_right l true r hj (by omega), join_right l true r (show L < j + 1 by omega) (by omega),
        join_right l true r (show L < j + 2 by omega) hu]
      exact ⟨(congrArg r (Fin.ext eq₀)).trans h₂, (congrArg r (Fin.ext eq₁)).trans h₁,
        (congrArg r (Fin.ext eq₂)).trans h₀⟩
    · rintro ⟨h₀, h₁⟩
      have ⟨j, hj, _⟩ := h₁
      apply h j.val (by omega) true
      have hm : j.val + 2 = L := by omega
      have hmid : (⟨j.val + 2, by omega⟩ : Fin (L + 1 + M)) = ⟨L, by omega⟩ := Fin.ext hm
      exact ⟨(join_left_endAt (k := j.val) (d := 1) l true true r hj).2 h₁,
        (join_left_endAt (k := j.val + 1) (d := 0) l true true r (by omega)).2 h₀,
        hmid ▸ join_middle l true r⟩
    · rintro ⟨h₀, h₁⟩
      have ⟨j, hj, _⟩ := h₁
      apply h L (by omega) true
      exact ⟨join_middle l true r,
        (join_right_endAt (k := L + 1) (d := 0) l true true r (by omega) (by omega)).2 h₀,
        (join_right_endAt (k := L + 2) (d := 1) l true true r (by omega) (by omega)).2 h₁⟩
    · rintro ⟨h₀, h₁⟩
      have ⟨j, hj, _⟩ := h₀
      have ⟨k, hk, _⟩ := h₁
      apply h j.val (by omega) true
      have hmid : (⟨j.val + 1, by omega⟩ : Fin (L + 1 + M)) = ⟨L, by omega⟩ :=
        Fin.ext (by change j.val + 1 = L; omega)
      exact ⟨(join_left_endAt (k := j.val) (d := 0) l true true r hj).2 h₀, hmid ▸ join_middle l true r,
        (join_right_endAt (k := j.val + 2) (d := 0) l true true r (by omega) (by omega)).2 h₁⟩
  · rintro ⟨hl, hr, hll, hrr, hlr⟩ k hk b ⟨h₀, h₁, h₂⟩
    by_cases hLeft : k + 2 < L
    · rw [join_left l true r (show k < L by omega)] at h₀
      rw [join_left l true r (show k + 1 < L by omega)] at h₁
      rw [join_left l true r hLeft] at h₂
      exact hl k hLeft b ⟨h₀, h₁, h₂⟩
    by_cases hRight : L < k
    · let j := L + M - (k + 2)
      have hj : j + 2 < M := by dsimp [j]; omega
      have eq₁ : L + M - (k + 1) = j + 1 := by dsimp [j]; omega
      have eq₂ : L + M - k = j + 2 := by dsimp [j]; omega
      apply hr j hj b
      rw [join_right l true r hRight (by omega)] at h₀
      rw [join_right l true r (show L < k + 1 by omega) (by omega)] at h₁
      rw [join_right l true r (show L < k + 2 by omega) hk] at h₂
      exact ⟨h₂, (congrArg r (Fin.ext eq₁.symm)).trans h₁,
        (congrArg r (Fin.ext eq₂.symm)).trans h₀⟩
    by_cases hm : k + 2 = L
    · have hmid : (⟨k + 2, hk⟩ : Fin (L + 1 + M)) = ⟨L, by omega⟩ := Fin.ext hm
      rw [hmid, join_middle] at h₂
      rw [← h₂] at h₀ h₁
      exact hll ⟨(join_left_endAt (k := k + 1) (d := 0) l true true r (by omega)).1 h₁,
        (join_left_endAt (k := k) (d := 1) l true true r (by omega)).1 h₀⟩
    by_cases hm : k + 1 = L
    · have hmid : (⟨k + 1, by omega⟩ : Fin (L + 1 + M)) = ⟨L, by omega⟩ := Fin.ext hm
      rw [hmid, join_middle] at h₁
      rw [← h₁] at h₀ h₂
      exact hlr ⟨(join_left_endAt (k := k) (d := 0) l true true r (by omega)).1 h₀,
        (join_right_endAt (k := k + 2) (d := 0) l true true r (by omega) hk).1 h₂⟩
    have hm : k = L := by omega
    subst k
    rw [join_middle] at h₀
    rw [← h₀] at h₁ h₂
    exact hrr ⟨(join_right_endAt (k := L + 1) (d := 0) l true true r (by omega) (by omega)).1 h₁,
      (join_right_endAt (k := L + 2) (d := 1) l true true r (by omega) hk).1 h₂⟩

private def joinEquiv (L M : ℕ) : Bool × (Word L × Word M) ≃ Word (L + 1 + M) where
  toFun p := join p.2.1 p.1 p.2.2
  invFun w := ⟨w ((Fin.last L).castAdd M),
    (fun j => w (j.castSucc.castAdd M)), fun j => w (j.rev.natAdd (L + 1))⟩
  left_inv := by
    rintro ⟨b, l, r⟩
    apply Prod.ext (join_middle l b r)
    apply Prod.ext <;> funext j <;> simp [join]
  right_inv w := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [join]
    · simp [join]

private theorem trueCount_join {L M : ℕ} (l : Word L) (b : Bool) (r : Word M) :
    trueCount (join l b r) = trueCount l + (if b then 1 else 0) + trueCount r := by
  unfold trueCount join
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  change trueCount (Fin.snoc l b) + (∑ j : Fin M, if r j.rev then 1 else 0) = _
  rw [trueCount_snoc]
  congr 1
  exact Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)

section Marked

variable {R : Type*} [CommSemiring R]

private def aTerm (X : R) {n : ℕ} (w : Word n) : R :=
  if IsAdmissible w ∧ ¬ lastIs w true then X ^ trueCount w else 0

private def bTerm (X : R) {n : ℕ} (w : Word n) : R :=
  if IsAdmissible w ∧ endOne w true then X ^ trueCount w else 0

private theorem sum_aTerm (X : R) (n : ℕ) : (∑ w : Word n, aTerm X w) = A X n :=
  (A_spec X n).symm

private theorem sum_bTerm (X : R) (n : ℕ) : (∑ w : Word n, bTerm X w) = B X n :=
  (B_spec X n).symm

private theorem ending_cases {n : ℕ} (w : Word n) :
    (¬ lastIs w true ∧ ¬ lastPair w true) ∨ endOne w true ∨
      (lastIs w true ∧ lastPair w true) := by
  by_cases h : lastIs w true
  · rcases (lastIs_split w true).mp h with he | hp
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr ⟨h, hp⟩)
  · exact Or.inl ⟨h, fun hp => h hp.1⟩

private theorem marked_term (X : R) {L M : ℕ} (l : Word L) (r : Word M) :
    (if IsAdmissible (join l true r) then X ^ trueCount (join l true r) else 0) =
      X * (aTerm X l * aTerm X r + bTerm X l * aTerm X r + aTerm X l * bTerm X r) := by
  rw [trueCount_join]
  simp only [admissible_join, aTerm, bTerm]
  by_cases hl : IsAdmissible l
  · by_cases hr : IsAdmissible r
    · rcases ending_cases l with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;>
        rcases ending_cases r with ⟨h₂, h₃⟩ | ⟨h₂, h₃⟩ | ⟨h₂, h₃⟩ <;>
        simp [endOne, hl, hr, h₀, h₁, h₂, h₃, pow_add, mul_assoc, mul_comm, mul_left_comm]
    · simp [hr]
  · simp [hl]

private theorem sum_pair_mul {α β : Type*} [Fintype α] [Fintype β] (f : α → R) (g : β → R) :
    (∑ p : α × β, f p.1 * g p.2) = (∑ a, f a) * (∑ b, g b) := by
  rw [Fintype.sum_prod_type, sum_mul]
  simp only [mul_sum]

private theorem marked_at (X : R) (L M : ℕ) :
    weighted X (fun w : Word (L + 1 + M) => w ⟨L, by omega⟩ = true) =
      X * (A X L * A X M + B X L * A X M + A X L * B X M) := by
  let f (w : Word (L + 1 + M)) :=
    if IsAdmissible w ∧ w ⟨L, by omega⟩ = true then X ^ trueCount w else 0
  change (∑ w, f w) = _
  calc
    (∑ w, f w) = ∑ p : Bool × (Word L × Word M), f (join p.2.1 p.1 p.2.2) :=
      (Fintype.sum_equiv (joinEquiv L M) _ f (fun _ => rfl)).symm
    _ = ∑ p : Word L × Word M, f (join p.1 true p.2) := by
      rw [Fintype.sum_prod_type, sum_bool]
      simp only [f, join_middle, Bool.false_eq_true, and_false, if_false, sum_const_zero, zero_add]
    _ = _ := by
      simp only [f, join_middle, and_true, marked_term, ← mul_sum, sum_add_distrib,
        sum_pair_mul, sum_aTerm, sum_bTerm]

private theorem weighted_eq_sum (X : R) {n : ℕ} (P : Word n → Prop) [DecidablePred P] :
    weighted X P = ∑ w ∈ (adm n).filter P, X ^ trueCount w := by
  simp only [weighted, adm, filter_filter, sum_filter]

/-- The `A` recurrence counts admissible words that are empty or end in false. -/
theorem A_sum (X : R) (n : ℕ) :
    A X n = ∑ w ∈ (adm n).filter (fun w => n = 0 ∨ lastIs w false), X ^ trueCount w := by
  rw [A_spec, ← weighted_eq_sum]
  exact weighted_congr X _ _ (fun w _ => not_lastIs w true)

/-- The `B` recurrence counts admissible words whose final true run has length one. -/
theorem B_sum (X : R) (n : ℕ) :
    B X n = ∑ w ∈ (adm n).filter (fun w => endOne w true), X ^ trueCount w := by
  rw [B_spec, sideB, weighted_eq_sum]

theorem marked_weighted (X : R) {n : ℕ} (i : Fin n) :
    weighted X (fun w => w i = true) =
      X * (A X i.val * A X (n - 1 - i.val) + B X i.val * A X (n - 1 - i.val) +
        A X i.val * B X (n - 1 - i.val)) := by
  generalize hL : i.val = L
  generalize hM : n - 1 - L = M
  have hi := i.isLt
  have hn : n = L + 1 + M := by omega
  clear hM hi
  subst n
  have hIdx : i = (⟨L, by omega⟩ : Fin (L + 1 + M)) := Fin.ext hL
  rw [hIdx]
  exact marked_at X L M

/-- The marked-true generating sum, with both halves counted by the append recurrence. -/
theorem marked_true_sum (X : R) {n : ℕ} (i : Fin n) :
    (∑ w ∈ (adm n).filter (fun w => w i = true), X ^ trueCount w) =
      X * (A X i.val * A X (n - 1 - i.val) + B X i.val * A X (n - 1 - i.val) +
        A X i.val * B X (n - 1 - i.val)) := by
  rw [← weighted_eq_sum, marked_weighted]

end Marked

end Miyadera2026.SmallNPolynomial

namespace Miyadera2026.ExactPolynomial

open Polynomial

noncomputable def sideNat : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => X
  | n + 4 => sideNat (n + 2) + X * sideNat (n + 1) + sideNat n

noncomputable def side (m : ℤ) : Polynomial ℤ := if 0 ≤ m then sideNat m.toNat else 0

@[simp] theorem side_neg (m : ℤ) (hm : m < 0) : side m = 0 := by
  simp [side, hm.not_ge]

@[simp] theorem side_nat (m : ℕ) : side (m : ℤ) = sideNat m := by
  simp [side]

theorem side_rec (m : ℤ) (hm : 0 < m) :
    side m = side (m - 2) + X * side (m - 3) + side (m - 4) := by
  have he : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm.le
  have hp : 0 < m.toNat := by omega
  rw [← he]
  generalize m.toNat = n at hp ⊢
  rcases n with _ | _ | _ | _ | n
  · omega
  · norm_num [side, sideNat]
  · norm_num [side, sideNat] <;> rfl
  · norm_num [side, sideNat] <;> rfl
  · rw [side_nat, sideNat]
    have h₂ : ((n + 1 + 1 + 1 + 1 : ℕ) : ℤ) - 2 = (n + 2 : ℕ) := by omega
    have h₃ : ((n + 1 + 1 + 1 + 1 : ℕ) : ℤ) - 3 = (n + 1 : ℕ) := by omega
    have h₄ : ((n + 1 + 1 + 1 + 1 : ℕ) : ℤ) - 4 = (n : ℤ) := by omega
    rw [h₂, h₃, h₄, side_nat, side_nat, side_nat]

noncomputable def marked (L M : ℕ) : Polynomial ℤ :=
  let a := fun k : ℤ => side ((L : ℤ) - k)
  let b := fun k : ℤ => side ((M : ℤ) - k)
  a 0 * b 0 + X * (a 0 * b 1 + a 1 * b 0) + a 1 * b 1 -
    X * (a 1 * b 2 + a 2 * b 1) - (a 1 * b 3 + a 3 * b 1) -
    (1 + X ^ 2) * (a 2 * b 2) - X * (a 2 * b 3 + a 3 * b 2)

end Miyadera2026.ExactPolynomial

namespace Miyadera2026.ExactPolynomial

open Finset SmallNPolynomial
open LaurentPolynomial
open scoped LaurentPolynomial

noncomputable section

/-- Substitute the Laurent polynomial `T 1 + T (-1)` into a side polynomial. -/
def evalSide : Polynomial ℤ →+* LaurentPolynomial ℤ :=
  Polynomial.eval₂RingHom LaurentPolynomial.C (T 1 + T (-1))

@[simp] theorem evalSide_X : evalSide Polynomial.X = T 1 + T (-1) := by
  simp [evalSide]

private theorem invert_evalSide (p : Polynomial ℤ) : invert (evalSide p) = evalSide p := by
  have h : invert.toRingHom.comp evalSide = evalSide := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [evalSide]
    · simp [add_comm]
  exact DFunLike.congr_fun h p

private def sideWeight (m : ℤ) : LaurentPolynomial ℤ :=
  evalSide (side m) + T (-1) * evalSide (side (m - 1)) + T (-2) * evalSide (side (m - 2))

private theorem sideWeight_neg {m : ℤ} (hm : m < 0) : sideWeight m = 0 := by
  simp [sideWeight, side_neg, hm, show m - 1 < 0 by omega, show m - 2 < 0 by omega]

private theorem sideWeight_zero : sideWeight 0 = 1 := by
  norm_num [sideWeight, side, sideNat]

private theorem sideWeight_step (n : ℕ) :
    sideWeight n = (if n = 0 then 1 else 0) +
      T (-1) * invert (sideWeight ((n : ℤ) - 1)) +
      T (-2) * invert (sideWeight ((n : ℤ) - 2)) := by
  rcases n with _ | n
  · simp [sideWeight_zero, sideWeight_neg]
  simp only [Nat.succ_ne_zero, if_false, zero_add]
  let m : ℤ := (n + 1 : ℕ)
  change sideWeight m = T (-1) * invert (sideWeight (m - 1)) +
    T (-2) * invert (sideWeight (m - 2))
  have hm : 0 < m := by dsimp [m]; omega
  simp only [sideWeight, map_add, map_mul, invert_T, neg_neg, invert_evalSide]
  rw [side_rec m hm]
  simp only [map_add, map_mul, evalSide_X, mul_add, ← mul_assoc, ← T_add]
  norm_num
  ring_nf

private theorem invert_sideWeight_step (n : ℕ) :
    invert (sideWeight n) = (if n = 0 then 1 else 0) +
      T 1 * sideWeight ((n : ℤ) - 1) + T 2 * sideWeight ((n : ℤ) - 2) := by
  have hinv (p : LaurentPolynomial ℤ) : invert (invert p) = p :=
    LaurentPolynomial.involutive_invert p
  conv_lhs => rw [sideWeight_step n]
  simp only [map_add, map_mul, invert_T, neg_neg, hinv]
  split <;> simp

private def scale (n : ℕ) : LaurentPolynomial ℤ := T (-(n : ℤ))

private theorem scale_step (n : ℕ) : scale (n + 1) = T (-1) * scale n := by
  simp only [scale, ← T_add]
  congr 1
  omega

private theorem scaled_runWeights (n : ℕ) :
    let r := runWeights (T (R := ℤ) 2) n
    scale n * r.falseOne = T (-1) * invert (sideWeight ((n : ℤ) - 1)) ∧
    scale n * r.falseTwo = T (-2) * invert (sideWeight ((n : ℤ) - 2)) ∧
    scale n * r.trueOne = T 1 * sideWeight ((n : ℤ) - 1) ∧
    scale n * r.trueTwo = T 2 * sideWeight ((n : ℤ) - 2) := by
  induction n with
  | zero => simp [runWeights, sideWeight_neg]
  | succ n ih =>
    obtain ⟨hf₁, hf₂, ht₁, ht₂⟩ := ih
    have hEmpty : scale n * (if n = 0 then 1 else 0) = if n = 0 then 1 else 0 := by
      split <;> simp_all [scale]
    have h₁ : ((n + 1 : ℕ) : ℤ) - 1 = n := by omega
    have h₂ : ((n + 1 : ℕ) : ℤ) - 2 = (n : ℤ) - 1 := by omega
    have htrue (p : LaurentPolynomial ℤ) :
        T (-1) * scale n * (T 2 * p) = T 1 * (scale n * p) := by
      calc
        _ = (T (-1) * T 2) * (scale n * p) := by ring
        _ = _ := by rw [← T_add]; norm_num
    simp only [runWeights, h₁, h₂, scale_step]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mul_assoc]
      congr 1
      rw [mul_add, mul_add, hEmpty, ht₁, ht₂, invert_sideWeight_step]
    · rw [mul_assoc, hf₁, ← mul_assoc, ← T_add]
      norm_num
    · rw [htrue]
      congr 1
      rw [mul_add, mul_add, hEmpty, hf₁, hf₂, sideWeight_step]
    · rw [htrue, ht₁, ← mul_assoc, ← T_add]
      norm_num

private theorem scaled_A (n : ℕ) :
    scale n * A (T (R := ℤ) 2) n = sideWeight n := by
  obtain ⟨hf₁, hf₂, _, _⟩ := scaled_runWeights n
  have hEmpty : scale n * (if n = 0 then 1 else 0) = if n = 0 then 1 else 0 := by
    split <;> simp_all [scale]
  rw [A, mul_add, mul_add, hEmpty, hf₁, hf₂, sideWeight_step]

private theorem scaled_B (n : ℕ) :
    scale n * B (T (R := ℤ) 2) n = T 1 * sideWeight ((n : ℤ) - 1) :=
  (scaled_runWeights n).2.2.1

private theorem surplus_eq_trueCount {n : ℕ} (w : Word n) :
    surplus w = 2 * (trueCount w : ℤ) - n := by
  unfold surplus trueCount
  calc
    (∑ j : Fin n, sgn (w j)) = ∑ j : Fin n, (2 * (if w j then 1 else 0) - 1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro j _
      cases w j <;> norm_num [sgn]
    _ = _ := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]

private def markedTrue {n : ℕ} (i : Fin n) : LaurentPolynomial ℤ :=
  ∑ w ∈ (adm n).filter (fun w => w i = true), T (surplus w)

private theorem markedTrue_eq {n : ℕ} (i : Fin n) :
    let L : ℕ := i.val
    let M : ℕ := n - 1 - i.val
    markedTrue i = T 1 * (sideWeight L * sideWeight M +
      T 1 * sideWeight ((L : ℤ) - 1) * sideWeight M +
      sideWeight L * (T 1 * sideWeight ((M : ℤ) - 1))) := by
  let L := i.val
  let M := n - 1 - i.val
  change markedTrue i = _
  have hi := i.isLt
  have hn : -(n : ℤ) + 2 = 1 + (-(L : ℤ) + -(M : ℤ)) := by dsimp [L, M]; omega
  calc
    markedTrue i = scale n * (∑ w ∈ (adm n).filter (fun w => w i = true),
        T (R := ℤ) 2 ^ trueCount w) := by
      rw [markedTrue, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      rw [scale, T_pow, ← T_add, surplus_eq_trueCount]
      congr 1
      omega
    _ = T 1 * ((scale L * A (T 2) L) * (scale M * A (T 2) M) +
          (scale L * B (T 2) L) * (scale M * A (T 2) M) +
          (scale L * A (T 2) L) * (scale M * B (T 2) M)) := by
      rw [marked_true_sum, ← mul_assoc, scale, ← T_add, hn, T_add, T_add]
      unfold scale
      ring
    _ = _ := by rw [scaled_A, scaled_A, scaled_B, scaled_B]

private theorem complement_adm {n : ℕ} {w : Word n} (hw : w ∈ adm n) :
    (fun j => !w j) ∈ adm n := by
  simp only [adm, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  intro j hj h
  exact hw j hj ⟨Bool.not_inj h.1, Bool.not_inj h.2⟩

private theorem complement_surplus {n : ℕ} (w : Word n) :
    surplus (fun j => !w j) = -surplus w := by
  simp only [surplus, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases w j <;> norm_num [sgn]

private theorem invert_markedTrue {n : ℕ} (i : Fin n) :
    invert (markedTrue i) = ∑ w ∈ (adm n).filter (fun w => w i ≠ true), T (surplus w) := by
  simp only [markedTrue, map_sum, invert_T]
  let flip (w : Word n) : Word n := fun j => !w j
  have hflip (w : Word n) : flip (flip w) = w := by funext j; simp [flip]
  refine Finset.sum_nbij' flip flip ?_ ?_ (fun w _ => hflip w) (fun w _ => hflip w) ?_
  · intro w hw
    obtain ⟨ha, hi⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨complement_adm ha, by simp [flip, hi]⟩
  · intro w hw
    obtain ⟨ha, hi⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨complement_adm ha, by simpa [flip] using hi⟩
  · intro w _
    rw [complement_surplus]

private theorem marked_difference_coeff {n : ℕ} (i : Fin n) (k : ℤ) :
    (markedTrue i - invert (markedTrue i)).coeff k = gcoef n i k := by
  rw [invert_markedTrue, markedTrue, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, LaurentPolynomial.T_apply,
    ← Finset.sum_filter]
  conv_rhs => rw [gcoef, ← Finset.sum_filter_add_sum_filter_not _ (fun w => w i = true)]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · rw [Finset.filter_comm]
    apply Finset.sum_congr rfl
    intro w hw
    simp [sgn, (Finset.mem_filter.mp hw).2]
  · rw [Finset.filter_comm]
    apply Finset.sum_congr rfl
    intro w hw
    simp [sgn, (Finset.mem_filter.mp hw).2]

private theorem marked_table {R : Type*} [CommRing R]
    (z w a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : R) (hzw : z * w = 1) :
    let u (t : R) := a₀ + t * a₁ + t ^ 2 * a₂
    let u' (t : R) := a₁ + t * a₂ + t ^ 2 * a₃
    let v (t : R) := b₀ + t * b₁ + t ^ 2 * b₂
    let v' (t : R) := b₁ + t * b₂ + t ^ 2 * b₃
    let f (p q : R) := p * (u q * v q + p * u' q * v q + u q * (p * v' q))
    let s := z + w
    f z w - f w z = (z - w) *
      (a₀ * b₀ + s * (a₀ * b₁ + a₁ * b₀) + a₁ * b₁ -
        s * (a₁ * b₂ + a₂ * b₁) - (a₁ * b₃ + a₃ * b₁) -
        (1 + s ^ 2) * (a₂ * b₂) - s * (a₂ * b₃ + a₃ * b₂)) := by
  dsimp only
  linear_combination (z - w) * (a₁ * b₁ - (z + w) * (a₁ * b₂ + a₂ * b₁) -
    (z * w + 1) * (a₁ * b₃ + a₃ * b₁) - (z ^ 2 + 3 * z * w + w ^ 2 + 1) * a₂ * b₂ -
    (z * w + 1) * (z + w) * (a₂ * b₃ + a₃ * b₂)) * hzw

private theorem marked_difference {n : ℕ} (i : Fin n) :
    markedTrue i - invert (markedTrue i) =
      (T 1 - T (-1)) * evalSide (marked i.val (n - 1 - i.val)) := by
  let L := i.val
  let M := n - 1 - i.val
  have hzw : (T 1 : LaurentPolynomial ℤ) * T (-1) = 1 := by rw [← T_add]; norm_num
  have hpos : (T 1 : LaurentPolynomial ℤ) ^ 2 = T 2 := by norm_num [T_pow]
  have hneg : (T (-1) : LaurentPolynomial ℤ) ^ 2 = T (-2) := by norm_num [T_pow]
  have table := marked_table (T 1) (T (-1))
    (evalSide (side L)) (evalSide (side ((L : ℤ) - 1)))
    (evalSide (side ((L : ℤ) - 2))) (evalSide (side ((L : ℤ) - 3)))
    (evalSide (side M)) (evalSide (side ((M : ℤ) - 1)))
    (evalSide (side ((M : ℤ) - 2))) (evalSide (side ((M : ℤ) - 3))) hzw
  rw [markedTrue_eq]
  have h₂ (x : ℤ) : x - 1 - 1 = x - 2 := by omega
  have h₃ (x : ℤ) : x - 1 - 2 = x - 3 := by omega
  simp only [sideWeight, map_add, map_mul, invert_T, neg_neg, invert_evalSide, marked,
    map_sub, map_one, map_pow, evalSide_X, sub_zero, h₂, h₃]
  dsimp only [L, M] at table
  simpa only [hpos, hneg] using table

private theorem laurent_finite_support (f : LaurentPolynomial ℤ) :
    ∃ N : ℕ, ∀ k : ℤ, (N : ℤ) < |k| → f.coeff k = 0 := by
  refine ⟨∑ j ∈ f.coeff.support, j.natAbs, fun k hk => ?_⟩
  by_contra hne
  have hs : k ∈ f.coeff.support := Finsupp.mem_support_iff.mpr hne
  have hle : k.natAbs ≤ ∑ j ∈ f.coeff.support, j.natAbs :=
    Finset.single_le_sum (fun j _ => Nat.zero_le j.natAbs) hs
  have hc : (k.natAbs : ℤ) ≤ ((∑ j ∈ f.coeff.support, j.natAbs : ℕ) : ℤ) := by
    exact_mod_cast hle
  exact (not_le_of_gt hk) (by simpa using hc)

/-- The evaluated marked polynomial provides the coefficient witness of `IsH`. -/
theorem marked_isH {n : ℕ} (i : Fin n) :
    IsH n i (fun k => (evalSide (marked i.val (n - 1 - i.val))).coeff k) := by
  let f := evalSide (marked i.val (n - 1 - i.val))
  change IsH n i (fun k => f.coeff k)
  refine ⟨laurent_finite_support f, fun k => ?_, fun k => ?_⟩
  · change f.coeff (-k) = f.coeff k
    rw [← LaurentPolynomial.invert_apply, invert_evalSide]
  · rw [← marked_difference_coeff i k, marked_difference, sub_mul, AddMonoidAlgebra.coeff_sub,
      Finsupp.sub_apply]
    simp only [T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
    rw [show (-1 : ℤ) + k = k - 1 by omega, show -(-1 : ℤ) + k = k + 1 by omega]

end

end Miyadera2026.ExactPolynomial

namespace Miyadera2026.ExactPolynomial

open Polynomial

def moment (B : ℕ → ℤ) (p : Polynomial ℤ) : ℤ := p.sum (fun k c => c * B k)

@[simp] private theorem moment_zero (B : ℕ → ℤ) : moment B 0 = 0 := by
  simp [moment]

@[simp] private theorem moment_monomial (B : ℕ → ℤ) (n : ℕ) (a : ℤ) :
    moment B (monomial n a) = a * B n := by
  simp [moment]

@[simp] private theorem moment_one (B : ℕ → ℤ) : moment B 1 = B 0 := by
  simpa only [monomial_zero_left, map_one, one_mul] using moment_monomial B 0 1

@[simp] private theorem moment_X_pow (B : ℕ → ℤ) (n : ℕ) :
    moment B (X ^ n) = B n := by
  rw [X_pow_eq_monomial, moment_monomial, one_mul]

@[simp] private theorem moment_X (B : ℕ → ℤ) : moment B X = B 1 := by
  simpa only [pow_one] using moment_X_pow B 1

@[simp] private theorem moment_add (B : ℕ → ℤ) (p q : Polynomial ℤ) :
    moment B (p + q) = moment B p + moment B q := by
  exact Polynomial.sum_add_index p q _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

@[simp] private theorem moment_sub (B : ℕ → ℤ) (p q : Polynomial ℤ) :
    moment B (p - q) = moment B p - moment B q := by
  have h := moment_add B (p - q) q
  rw [sub_add_cancel] at h
  omega

private theorem moment_X_mul (B : ℕ → ℤ) (p : Polynomial ℤ) :
    moment B (X * p) = moment (fun k => B (1 + k)) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [mul_add, hp, hq]
  | monomial n a => simp [Polynomial.X, monomial_mul_monomial]

private theorem moment_X_sq_mul (B : ℕ → ℤ) (p : Polynomial ℤ) :
    moment B (X ^ 2 * p) = moment (fun k => B (2 + k)) p := by
  simp only [pow_two, mul_assoc, moment_X_mul, ← Nat.add_assoc]

private theorem moment_weight_sub_double (B A : ℕ → ℤ) (p : Polynomial ℤ) :
    moment (fun k => B k - 2 * A k) p = moment B p - 2 * moment A p := by
  simp only [moment, Polynomial.sum_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem moment_sideNat_nonneg (n : ℕ) (B : ℕ → ℤ) (hB : ∀ k, 0 ≤ B k) :
    0 ≤ moment B (sideNat n) := by
  induction n using Nat.strong_induction_on generalizing B with
  | h n ih =>
    rcases n with _ | _ | _ | _ | n
    · simpa [sideNat] using hB 0
    · simp [sideNat]
    · simpa [sideNat] using hB 0
    · simpa [sideNat] using hB 1
    · rw [sideNat, moment_add, moment_add, moment_X_mul]
      exact add_nonneg (add_nonneg (ih (n + 2) (by omega) B hB)
        (ih (n + 1) (by omega) _ (fun k => hB (1 + k)))) (ih n (by omega) B hB)

private theorem moment_side_nonneg (B : ℕ → ℤ) (hB : ∀ k, 0 ≤ B k) (n : ℤ) :
    0 ≤ moment B (side n) := by
  by_cases hn : 0 ≤ n
  · simpa [side, hn] using moment_sideNat_nonneg n.toNat B hB
  · simp [side, hn]

private theorem moment_sideNat_pos (B : ℕ → ℤ) (hB : ∀ k, 0 < B k)
    (n : ℕ) (hn : n = 0 ∨ 2 ≤ n) : 0 < moment B (sideNat n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | _ | _ | n
    · simpa [sideNat] using hB 0
    · omega
    · simpa [sideNat] using hB 0
    · simpa [sideNat] using hB 1
    · rw [sideNat, moment_add, moment_add, moment_X_mul]
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
        (ih (n + 2) (by omega) (by omega))
        (moment_sideNat_nonneg (n + 1) _ (fun k => (hB (1 + k)).le)))
        (moment_sideNat_nonneg n B (fun k => (hB k).le))

private theorem moment_side_pos (B : ℕ → ℤ) (hB : ∀ k, 0 < B k)
    (n : ℤ) (hn : n = 0 ∨ 2 ≤ n) : 0 < moment B (side n) := by
  have h : 0 ≤ n := by omega
  simpa [side, h] using moment_sideNat_pos B hB n.toNat (by omega)

private theorem marked_comm (L M : ℕ) : marked L M = marked M L := by
  unfold marked
  ring

private theorem side_rec_at (m k : ℤ) (h : k < m) :
    side (m - k) = side (m - (k + 2)) + X * side (m - (k + 3)) + side (m - (k + 4)) := by
  simpa only [sub_sub] using side_rec (m - k) (by omega)

private theorem marked_rec_left (L M : ℕ) (hL : 7 ≤ L) :
    marked L M = marked (L - 2) M + X * marked (L - 3) M + marked (L - 4) M := by
  have h0 := side_rec_at (L : ℤ) 0 (by omega)
  have h1 := side_rec_at (L : ℤ) 1 (by omega)
  have h2 := side_rec_at (L : ℤ) 2 (by omega)
  have h3 := side_rec_at (L : ℤ) 3 (by omega)
  norm_num at h0 h1 h2 h3
  simp only [marked, Nat.cast_sub (show 2 ≤ L by omega), Nat.cast_sub (show 3 ≤ L by omega),
    Nat.cast_sub (show 4 ≤ L by omega), Nat.cast_ofNat, sub_zero, sub_sub]
  norm_num
  conv_lhs => rw [h3, h2, h1, h0]
  ring

private theorem marked_rec_right (L M : ℕ) (hM : 7 ≤ M) :
    marked L M = marked L (M - 2) + X * marked L (M - 3) + marked L (M - 4) := by
  rw [marked_comm L M, marked_rec_left M L hM, marked_comm (M - 2) L,
    marked_comm (M - 3) L, marked_comm (M - 4) L]

private theorem marked_zero_left (M : ℕ) :
    marked 0 M = side (M : ℤ) + X * side ((M : ℤ) - 1) := by
  norm_num [marked, side, sideNat]

private theorem marked_one_left (M : ℕ) (hM : 5 ≤ M) :
    marked 1 M = X ^ 2 * side ((M : ℤ) - 3) +
      X * side ((M : ℤ) - 4) + X * side ((M : ℤ) - 4) + side ((M : ℤ) - 5) := by
  calc
    marked 1 M = X * side (M : ℤ) + side ((M : ℤ) - 1) -
        X * side ((M : ℤ) - 2) - side ((M : ℤ) - 3) := by
      norm_num [marked, side, sideNat]
    _ = _ := by
      have h0 := side_rec_at (M : ℤ) 0 (by omega)
      have h1 := side_rec_at (M : ℤ) 1 (by omega)
      norm_num [-side_nat] at h0 h1
      rw [h1, h0]
      ring

private theorem marked_two_left (M : ℕ) (hM : 4 ≤ M) :
    marked 2 M = side ((M : ℤ) - 4) - X ^ 2 * side ((M : ℤ) - 2) := by
  calc
    marked 2 M = side (M : ℤ) - (1 + X ^ 2) * side ((M : ℤ) - 2) -
        X * side ((M : ℤ) - 3) := by
      unfold marked
      norm_num [side, Int.toNat, sideNat]
    _ = _ := by
      rw [side_rec (M : ℤ) (by omega)]
      ring

private noncomputable def smallMarked (L M : ℕ) : Polynomial ℤ :=
  match L, M with
  | 3, 3 => monomial 2 3 - 1
  | 3, 4 | 4, 3 => monomial 1 2 + X ^ 3
  | 3, 5 | 5, 3 => monomial 2 4 - 1
  | 3, 6 | 6, 3 => X + monomial 3 4
  | 4, 4 => monomial 0 3 + monomial 2 2
  | 4, 5 | 5, 4 => monomial 1 5
  | 4, 6 | 6, 4 => monomial 0 4 + monomial 2 3 + X ^ 4
  | 5, 5 => monomial 2 5 - X ^ 4
  | 5, 6 | 6, 5 => monomial 1 4 + monomial 3 3
  | 6, 6 => monomial 0 5 + monomial 2 2 + monomial 4 5
  | _, _ => 0

private theorem marked_small_eq (L M : ℕ) (hL : 3 ≤ L) (hL' : L < 7)
    (hM : 3 ≤ M) (hM' : M < 7) : marked L M = smallMarked L M := by
  interval_cases L <;> interval_cases M <;>
    norm_num [marked, smallMarked, side, Int.toNat, sideNat,
      ← C_mul_X_pow_eq_monomial, C_eq_intCast] <;> ring

private theorem marked_small_pos (B : ℕ → ℤ) (hpos : ∀ k, 0 < B k)
    (hlo : ∀ k, 2 * B k ≤ B (k + 2)) (hhi : ∀ k, B (k + 2) ≤ 4 * B k)
    (L M : ℕ) (hL : 3 ≤ L) (hL' : L < 7) (hM : 3 ≤ M) (hM' : M < 7) :
    0 < moment B (marked L M) := by
  rw [marked_small_eq L M hL hL' hM hM']
  have hp0 := hpos 0
  have hp1 := hpos 1
  have hp2 := hpos 2
  have hp3 := hpos 3
  have hp4 := hpos 4
  have hl : 2 * B 0 ≤ B 2 := hlo 0
  have hh : B 4 ≤ 4 * B 2 := hhi 2
  interval_cases L <;> interval_cases M <;> simp only [smallMarked, moment_add, moment_sub,
    moment_monomial, moment_one, moment_X, moment_X_pow] <;> omega

private theorem marked_interior_pos (B : ℕ → ℤ) (hpos : ∀ k, 0 < B k)
    (hlo : ∀ k, 2 * B k ≤ B (k + 2)) (hhi : ∀ k, B (k + 2) ≤ 4 * B k)
    (L M : ℕ) (hL : 3 ≤ L) (hM : 3 ≤ M) : 0 < moment B (marked L M) := by
  suffices ∀ (n L M : ℕ), L + M = n → 3 ≤ L → 3 ≤ M → ∀ (B : ℕ → ℤ),
      (∀ k, 0 < B k) → (∀ k, 2 * B k ≤ B (k + 2)) → (∀ k, B (k + 2) ≤ 4 * B k) →
      0 < moment B (marked L M) from this (L + M) L M rfl hL hM B hpos hlo hhi
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L M hn hL hM B hpos hlo hhi
    by_cases hL' : 7 ≤ L
    · rw [marked_rec_left L M hL', moment_add, moment_add, moment_X_mul]
      exact add_pos (add_pos
        (ih _ (by omega) (L - 2) M rfl (by omega) hM B hpos hlo hhi)
        (ih _ (by omega) (L - 3) M rfl (by omega) hM _ (fun k => hpos (1 + k))
          (fun k => by simpa only [Nat.add_assoc] using hlo (1 + k))
          (fun k => by simpa only [Nat.add_assoc] using hhi (1 + k))))
        (ih _ (by omega) (L - 4) M rfl (by omega) hM B hpos hlo hhi)
    by_cases hM' : 7 ≤ M
    · rw [marked_rec_right L M hM', moment_add, moment_add, moment_X_mul]
      exact add_pos (add_pos
        (ih _ (by omega) L (M - 2) rfl hL (by omega) B hpos hlo hhi)
        (ih _ (by omega) L (M - 3) rfl hL (by omega) _ (fun k => hpos (1 + k))
          (fun k => by simpa only [Nat.add_assoc] using hlo (1 + k))
          (fun k => by simpa only [Nat.add_assoc] using hhi (1 + k))))
        (ih _ (by omega) L (M - 4) rfl hL (by omega) B hpos hlo hhi)
    exact marked_small_pos B hpos hlo hhi L M hL (by omega) hM (by omega)

private theorem marked_two_moment_neg (B : ℕ → ℤ) (hpos : ∀ k, 0 < B k)
    (hlo : ∀ k, 2 * B k ≤ B (k + 2)) (M : ℕ) (hM : 4 ≤ M) :
    moment B (marked 2 M) < 0 := by
  rw [marked_two_left M hM, moment_sub, moment_X_sq_mul]
  have hshift := moment_side_nonneg (fun k => B (2 + k) - 2 * B k)
    (fun k => sub_nonneg.mpr (by simpa only [Nat.add_comm] using hlo k)) ((M : ℤ) - 2)
  rw [moment_weight_sub_double] at hshift
  have hpos' := moment_side_pos B hpos ((M : ℤ) - 2) (by omega)
  have hrec := congrArg (moment B) (side_rec_at (M : ℤ) 2 (by omega))
  norm_num only [show (2 : ℤ) + 2 = 4 by decide, show (2 : ℤ) + 3 = 5 by decide,
    show (2 : ℤ) + 4 = 6 by decide, moment_add, moment_X_mul] at hrec
  have h₅ := moment_side_nonneg (fun k => B (1 + k)) (fun k => (hpos (1 + k)).le) ((M : ℤ) - 5)
  have h₆ := moment_side_nonneg B (fun k => (hpos k).le) ((M : ℤ) - 6)
  omega

private theorem marked_moment_sign_ordered (B : ℕ → ℤ) (hpos : ∀ k, 0 < B k)
    (hlo : ∀ k, 2 * B k ≤ B (k + 2)) (hhi : ∀ k, B (k + 2) ≤ 4 * B k)
    (L M : ℕ) (hn : 6 ≤ L + M) (hLM : L ≤ M) :
    ((L = 2 ∨ M = 2) → moment B (marked L M) < 0) ∧
      (¬(L = 2 ∨ M = 2) → 0 < moment B (marked L M)) := by
  constructor
  · intro h
    have hL : L = 2 := by omega
    subst L
    exact marked_two_moment_neg B hpos hlo M (by omega)
  · intro h
    rcases L with _ | _ | _ | L
    · rw [marked_zero_left, moment_add, moment_X_mul]
      exact add_pos_of_pos_of_nonneg (moment_side_pos B hpos _ (by omega))
        (moment_side_nonneg _ (fun k => (hpos (1 + k)).le) _)
    · rw [marked_one_left M (by omega), moment_add, moment_add, moment_add,
        moment_X_sq_mul, moment_X_mul]
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
        (moment_side_pos _ (fun k => hpos (2 + k)) _ (by omega))
        (moment_side_nonneg _ (fun k => (hpos (1 + k)).le) _))
        (moment_side_nonneg _ (fun k => (hpos (1 + k)).le) _))
        (moment_side_nonneg B (fun k => (hpos k).le) _)
    · omega
    · exact marked_interior_pos B hpos hlo hhi _ M (by omega) (by omega)

theorem marked_moment_sign (B : ℕ → ℤ) (hpos : ∀ k, 0 < B k)
    (hlo : ∀ k, 2 * B k ≤ B (k + 2)) (hhi : ∀ k, B (k + 2) ≤ 4 * B k)
    (L M : ℕ) (hn : 6 ≤ L + M) :
    ((L = 2 ∨ M = 2) → moment B (marked L M) < 0) ∧
      (¬(L = 2 ∨ M = 2) → 0 < moment B (marked L M)) := by
  rcases le_total L M with h | h
  · exact marked_moment_sign_ordered B hpos hlo hhi L M hn h
  · simpa only [marked_comm M L, or_comm (a := M = 2) (b := L = 2)] using
      marked_moment_sign_ordered B hpos hlo hhi M L (by omega) h

end Miyadera2026.ExactPolynomial

namespace Miyadera2026.ExactPolynomial

open Finset Polynomial LaurentPolynomial

private def middle (k : ℕ) : ℤ := Nat.choose k (k / 2)

private theorem middle_pos (k : ℕ) : 0 < middle k := by
  unfold middle
  exact_mod_cast (Nat.choose_pos (Nat.div_le_self k 2))

private theorem middle_bounds (k : ℕ) :
    2 * middle k ≤ middle (k + 2) ∧ middle (k + 2) ≤ 4 * middle k := by
  let r := k / 2
  have hr : (k + 2) / 2 = r + 1 := by dsimp [r]; omega
  have hpascal : (k+2).choose (r+1) = k.choose r + k.choose r +
      (if r = 0 then 0 else k.choose (r - 1)) + k.choose (r+1) := by
    rw [Nat.choose_succ_succ' (k+1) r, Nat.choose_succ_succ' k r]
    rcases r with _ | r
    · simp
      omega
    · simp [Nat.choose_succ_succ']
      omega
  have h₁ : k.choose (r - 1) ≤ k.choose r := Nat.choose_le_middle (r - 1) k
  have h₂ : k.choose (r + 1) ≤ k.choose r := Nat.choose_le_middle (r + 1) k
  have h₃ : (if r = 0 then 0 else k.choose (r - 1)) ≤ k.choose r := by split <;> omega
  have hb : 2 * k.choose r ≤ (k+2).choose (r+1) ∧
      (k+2).choose (r+1) ≤ 4 * k.choose r := by omega
  unfold middle
  rw [hr]
  exact_mod_cast hb

private theorem coeff_term (c : ℤ) (k j : ℕ) (t : ℤ) :
    ((LaurentPolynomial.C c : LaurentPolynomial ℤ) *
      (T 1 ^ j * T (-1) ^ (k - j) * (k.choose j : LaurentPolynomial ℤ))).coeff t =
      if (j : ℤ) - ((k - j : ℕ) : ℤ) = t then c * k.choose j else 0 := by
  rw [show (k.choose j : LaurentPolynomial ℤ) = LaurentPolynomial.C (k.choose j : ℤ) by simp]
  rw [T_pow, T_pow, mul_one, mul_neg_one, ← T_add]
  rw [show (j : ℤ) + -((k - j : ℕ) : ℤ) = (j : ℤ) - ((k - j : ℕ) : ℤ) by ring]
  rw [mul_comm (T _) (LaurentPolynomial.C _), ← mul_assoc, ← map_mul, ← single_eq_C_mul_T]
  exact Finsupp.single_apply

private theorem coeff_power (c : ℤ) (k t : ℕ) (ht : t < 2) :
    ((LaurentPolynomial.C c : LaurentPolynomial ℤ) * (T 1 + T (-1)) ^ k).coeff t =
      if k % 2 = t then c * middle k else 0 := by
  rw [add_pow, mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [coeff_term]
  by_cases h : k % 2 = t
  · rw [if_pos h, sum_eq_single (k / 2 + t)]
    · rw [if_pos (by omega)]
      unfold middle
      have he : k - (k / 2 + t) = k / 2 := by omega
      rw [← Nat.choose_symm (show k / 2 + t ≤ k by omega), he]
    · intro j hj hjne
      have hle : j ≤ k := by simpa using (mem_range.mp hj)
      rw [if_neg (by omega)]
    · intro hk
      exfalso
      exact hk (mem_range.mpr (by omega))
  · rw [if_neg h]
    apply sum_eq_zero
    intro j hj
    have hle : j ≤ k := by simpa using (mem_range.mp hj)
    rw [if_neg (by omega)]

private noncomputable def middleEval : Polynomial ℤ →+* LaurentPolynomial ℤ :=
  eval₂RingHom LaurentPolynomial.C (T 1 + T (-1))

private theorem middleEval_coeff (p : Polynomial ℤ) :
    (middleEval p).coeff 0 + (middleEval p).coeff 1 = p.sum (fun k c => c * middle k) := by
  have he : middleEval p = p.sum (fun k c => LaurentPolynomial.C c * (T 1 + T (-1)) ^ k) :=
    eval₂_eq_sum
  rw [he]
  unfold Polynomial.sum
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  have h₀ := coeff_power (p.coeff k) k 0 (by decide)
  have h₁ := coeff_power (p.coeff k) k 1 (by decide)
  simp only [Nat.cast_zero, Nat.cast_one] at h₀ h₁
  rw [h₀, h₁]
  by_cases h : k % 2 = 0
  · simp [h]
  · have h' : k % 2 = 1 := by omega
    simp [h']

end Miyadera2026.ExactPolynomial

namespace Miyadera2026.ExactPolynomial

private theorem large_n_of_marked
    (h_exists : ∀ (n : ℕ) (i : Fin n) (h : ℤ → ℤ),
      IsH n i h → ∀ k, h k ≠ 0 → (k + n + 1) % 2 = 0)
    (h_via : ∀ (n : ℕ) (i : Fin n) (h : ℤ → ℤ),
      IsH n i h → D n i = h (if n % 2 = 0 then 1 else 0))
    (h_w : ∀ (n : ℕ) (_ : 7 ≤ n) (i : Fin n),
      ((i.val = 2 ∨ i.val + 3 = n) → W n i < 0) ∧
      (¬ (i.val = 2 ∨ i.val + 3 = n) → 0 < W n i))
    (n : ℕ) (hn : 243 ≤ n) (i : Fin n) :
    D n i ≠ 0 ∧ W n i ≠ 0 ∧ (0 < D n i ↔ 0 < W n i) := by
  let h : ℤ → ℤ := fun k => (evalSide (marked i.val (n - 1 - i.val))).coeff k
  have hh : IsH n i h := marked_isH i
  have hpar := h_exists n i h hh
  have hd := h_via n i h hh
  have hmiddle := middleEval_coeff (marked i.val (n - 1 - i.val))
  change h 0 + h 1 = moment middle (marked i.val (n - 1 - i.val)) at hmiddle
  have hdm : D n i = moment middle (marked i.val (n - 1 - i.val)) := by
    by_cases hn₀ : n % 2 = 0
    · have hz : h 0 = 0 := by
        by_contra hc
        have hp := hpar 0 hc
        omega
      rw [if_pos hn₀] at hd
      rw [hz, zero_add] at hmiddle
      exact hd.trans hmiddle
    · have hz : h 1 = 0 := by
        by_contra hc
        have hp := hpar 1 hc
        omega
      rw [if_neg hn₀] at hd
      rw [hz, add_zero] at hmiddle
      exact hd.trans hmiddle
  have hi := i.isLt
  have hs := marked_moment_sign middle middle_pos (fun k => (middle_bounds k).1)
    (fun k => (middle_bounds k).2) i.val (n - 1 - i.val) (by omega)
  rw [← hdm] at hs
  have hw := h_w n (by omega) i
  by_cases hneg : i.val = 2 ∨ i.val + 3 = n
  · have hdneg := hs.1 (by omega)
    have hwneg := hw.1 hneg
    exact ⟨ne_of_lt hdneg, ne_of_lt hwneg, iff_of_false (not_lt.mpr hdneg.le) (not_lt.mpr hwneg.le)⟩
  · have hdpos := hs.2 (by omega)
    have hwpos := hw.2 hneg
    exact ⟨ne_of_gt hdpos, ne_of_gt hwpos, iff_of_true hdpos hwpos⟩

end Miyadera2026.ExactPolynomial

open Miyadera2026

theorem solution (n : ℕ) (hn : 243 ≤ n) (i : Fin n) :
    D n i ≠ 0 ∧ W n i ≠ 0 ∧ (0 < D n i ↔ 0 < W n i) :=
  ExactPolynomial.large_n_of_marked (fun n i => (Miyadera2026.H_exists n i).2)
    (fun n i h hh => (Miyadera2026.D_via_H n i h hh).2.1) Miyadera2026.W_sign n hn i
