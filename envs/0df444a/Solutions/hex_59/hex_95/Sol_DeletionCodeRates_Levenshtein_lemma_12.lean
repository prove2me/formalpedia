-- Prove2me | solution 1 for DeletionCodeRates.Levenshtein.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T13:53:27.696327+00:00
-- url     : https://prove2.me/submissions/1b92104d-c61c-42df-8743-6f8d0785f4a9

import Definitions.hex_80.hex_db.Def_DeletionCodeRates_Levenshtein_GenFun

set_option autoImplicit false

open MvPowerSeries
open DeletionCodeRates.Levenshtein

namespace DeletionCodeRates.Levenshtein

private abbrev Bit := Fin 2
private abbrev Series := MvPowerSeries (Fin 2) ℚ
private noncomputable abbrev x : Series := X 0
private noncomputable abbrev y : Series := X 1

private def other (a : Bit) : Bit := if a = 0 then 1 else 0

private theorem other_ne (a : Bit) : other a ≠ a := by
  fin_cases a <;> decide

private theorem other_other (a : Bit) : other (other a) = a := by
  fin_cases a <;> decide

private theorem eq_or_other (a b : Bit) : b = a ∨ b = other a := by
  fin_cases a <;> fin_cases b <;> decide

/-- The run increments from reading a suffix after the bit `a`. -/
private def changes (a : Bit) : List Bit → ℕ
  | [] => 0
  | b :: c => if a = b then changes b c else (changes b c).succ

private theorem runs_cons (a : Bit) (c : List Bit) : runs (a :: c) = (changes a c).succ := by
  induction c generalizing a with
  | nil => rfl
  | cons b c ih =>
    rw [runs, changes, ih]
    split <;> omega

/-- The witness remaining after greedily scanning one bit. -/
private def consume (b : Bit) : List Bit → List Bit
  | [] => []
  | a :: w => if a = b then w else a :: w

private theorem consume_sublist (b : Bit) (w c : List Bit) :
    (consume b w).Sublist c ↔ w.Sublist (b :: c) := by
  cases w with
  | nil => simp [consume]
  | cons a w =>
    by_cases h : a = b
    · subst b
      simp [consume, List.cons_sublist_cons]
    · simp [consume, h, List.sublist_cons_iff]

private theorem mem_binWords (n : ℕ) (c : List Bit) : c ∈ binWords n ↔ c.length = n := by
  simp only [binWords, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩
    simp
  · intro h
    subst n
    exact ⟨c.get, List.ofFn_get c⟩

private noncomputable def words (a : Bit) (w : List Bit) (n r : ℕ) : Finset (List Bit) :=
  (binWords n).filter (fun c => changes a c = r ∧ w.Sublist c)

private theorem mem_words {a : Bit} {w c : List Bit} {n r : ℕ} :
    c ∈ words a w n r ↔ c.length = n ∧ changes a c = r ∧ w.Sublist c := by
  simp [words, mem_binWords]

private def consEmb (b : Bit) : List Bit ↪ List Bit :=
  ⟨List.cons b, fun _ _ h => (List.cons.inj h).2⟩

@[simp] private theorem consEmb_apply (b : Bit) (c : List Bit) : consEmb b c = b :: c := rfl

private noncomputable def sameBranch (a : Bit) (w : List Bit) (n r : ℕ) : Finset (List Bit) :=
  (words a (consume a w) n r).map (consEmb a)

private noncomputable def flipBranch (a : Bit) (w : List Bit) (n : ℕ) : ℕ → Finset (List Bit)
  | 0 => ∅
  | r + 1 => (words (other a) (consume (other a) w) n r).map (consEmb (other a))

private theorem words_split (a : Bit) (w : List Bit) (n r : ℕ) :
    words a w (n + 1) r = sameBranch a w n r ∪ flipBranch a w n r := by
  classical
  ext c
  cases c with
  | nil => cases r <;> simp [mem_words, sameBranch, flipBranch]
  | cons b c =>
    rcases eq_or_other a b with h | h <;> subst b <;> cases r <;>
      simp [mem_words, sameBranch, flipBranch, changes, consume_sublist, other_ne,
        Ne.symm (other_ne a)]

private theorem card_words_split (a : Bit) (w : List Bit) (n r : ℕ) :
    (words a w (n + 1) r).card = (words a (consume a w) n r).card +
      (match r with
       | 0 => 0
       | s + 1 => (words (other a) (consume (other a) w) n s).card) := by
  classical
  rw [words_split, Finset.card_union_of_disjoint]
  · cases r <;> simp [sameBranch, flipBranch]
  · cases r with
    | zero => simp [flipBranch]
    | succ r =>
      refine Finset.disjoint_left.mpr ?_
      simp only [sameBranch, flipBranch, Finset.mem_map]
      rintro _ ⟨c, _, rfl⟩ ⟨cs, _, h⟩
      exact other_ne a (List.cons.inj h).1

private theorem words_short {a : Bit} {w : List Bit} {n r : ℕ} (h : n < w.length) :
    words a w n r = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨hlen, _, hsub⟩ := mem_words.mp hc
  exact (Nat.not_le_of_lt h) (hlen ▸ hsub.length_le)

/-- The suffix series, with the preceding bit and the unconsumed witness fixed. -/
private noncomputable def remaining (a : Bit) (w : List Bit) : Series :=
  fun e => ((words a w (w.length + e 0) (e 1)).card : ℚ)

private theorem mono2_zero (d r : ℕ) : mono2 d r 0 = d := rfl
private theorem mono2_one (d r : ℕ) : mono2 d r 1 = r := rfl

private theorem coeff_ext (p q : Series)
    (h : ∀ d r : ℕ, coeff (mono2 d r) p = coeff (mono2 d r) q) : p = q := by
  apply MvPowerSeries.ext
  intro e
  have he : mono2 (e 0) (e 1) = e := by
    ext i
    fin_cases i <;> rfl
  simpa only [he] using h (e 0) (e 1)

private theorem coeff_remaining (a : Bit) (w : List Bit) (d r : ℕ) :
    coeff (mono2 d r) (remaining a w) = ((words a w (w.length + d) r).card : ℚ) := rfl

private theorem coeff_x (p : Series) (d r : ℕ) :
    coeff (mono2 d r) (x * p) = match d with
    | 0 => 0
    | k + 1 => coeff (mono2 k r) p := by
  classical
  rw [show x = monomial (Finsupp.single 0 1) (1 : ℚ) from X_def 0, coeff_monomial_mul]
  cases d with
  | zero =>
    have hn : ¬Finsupp.single (0 : Fin 2) 1 ≤ mono2 0 r := by
      intro h
      have := h 0
      simp [mono2_zero] at this
    simp [hn]
  | succ d =>
    have he : mono2 (d + 1) r = Finsupp.single 0 1 + mono2 d r := by
      ext i
      fin_cases i <;> simp [mono2_zero, mono2_one, Nat.add_comm]
    rw [he, if_pos le_self_add, add_tsub_cancel_left, one_mul]

private theorem coeff_y (p : Series) (d r : ℕ) :
    coeff (mono2 d r) (y * p) = match r with
    | 0 => 0
    | k + 1 => coeff (mono2 d k) p := by
  classical
  rw [show y = monomial (Finsupp.single 1 1) (1 : ℚ) from X_def 1, coeff_monomial_mul]
  cases r with
  | zero =>
    have hn : ¬Finsupp.single (1 : Fin 2) 1 ≤ mono2 d 0 := by
      intro h
      have := h 1
      simp [mono2_one] at this
    simp [hn]
  | succ r =>
    have he : mono2 d (r + 1) = Finsupp.single 1 1 + mono2 d r := by
      ext i
      fin_cases i <;> simp [mono2_zero, mono2_one, Nat.add_comm]
    rw [he, if_pos le_self_add, add_tsub_cancel_left, one_mul]

private theorem words_nil_zero (a : Bit) (r : ℕ) :
    words a [] 0 r = if r = 0 then {[]} else ∅ := by
  classical
  ext c
  cases c <;> cases r <;> simp [mem_words, changes]

private theorem tail_card (a b : Bit) (n r : ℕ) :
    (words a [] n r).card = (words b [] n r).card := by
  induction n generalizing a b r with
  | zero => rw [words_nil_zero, words_nil_zero]
  | succ n ih =>
    rw [card_words_split, card_words_split]
    cases r <;> simp only [consume] <;> congr 1 <;> apply ih

private theorem solve_linear {k p q : Series} (hk : constantCoeff k = 0)
    (h : p = q + k * p) : p = (1 - k)⁻¹ * q := by
  have hcancel : (1 - k)⁻¹ * (1 - k) = 1 :=
    MvPowerSeries.inv_mul_cancel _ (by simp [hk])
  have hmul : (1 - k) * p = q := by
    rw [sub_mul, one_mul]
    exact sub_eq_of_eq_add h
  calc
    p = ((1 - k)⁻¹ * (1 - k)) * p := by rw [hcancel, one_mul]
    _ = (1 - k)⁻¹ * q := by rw [mul_assoc, hmul]

private theorem remaining_nil (a : Bit) : remaining a [] = Ttail x y := by
  have h : remaining a [] = 1 + x * (1 + y) * remaining a [] := by
    apply coeff_ext
    intro d r
    rw [mul_assoc, add_mul, one_mul]
    cases d with
    | zero =>
      cases r <;>
        simp [coeff_x, coeff_remaining, words_nil_zero, coeff_one, mono2_zero, mono2_one,
          Finsupp.ext_iff]
    | succ d =>
      have hne : mono2 (d + 1) r ≠ 0 := by
        intro h
        have := congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
        simp [mono2_zero] at this
      cases r <;>
        simp [coeff_x, coeff_y, coeff_remaining, coeff_one, hne, card_words_split,
          consume, tail_card (other a) a]
  simpa [Ttail] using (solve_linear (by simp [x]) h)

private theorem remaining_same (a : Bit) (w : List Bit) :
    remaining a (a :: w) = remaining a w + x * (y * remaining (other a) (a :: w)) := by
  apply coeff_ext
  intro d r
  simp only [map_add, coeff_x, coeff_y, coeff_remaining, List.length_cons, Nat.succ_add]
  rw [card_words_split]
  cases d <;> cases r <;>
    simp [consume, Ne.symm (other_ne a), words_short, Nat.add_assoc]

private theorem remaining_other (a : Bit) (w : List Bit) :
    remaining (other a) (a :: w) = y * remaining a w + x * remaining (other a) (a :: w) := by
  apply coeff_ext
  intro d r
  simp only [map_add, coeff_x, coeff_y, coeff_remaining, List.length_cons, Nat.succ_add]
  rw [card_words_split]
  cases d <;> cases r <;>
    simp [consume, Ne.symm (other_ne a), other_other, words_short, Nat.add_assoc, Nat.add_left_comm, add_comm]

private theorem remaining_next (a b : Bit) (w : List Bit) :
    remaining a (b :: w) = Gtrans a b * remaining b w := by
  have hflip : remaining (other b) (b :: w) = (1 - x)⁻¹ * (y * remaining b w) :=
    solve_linear (by simp [x]) (remaining_other b w)
  rcases eq_or_other b a with h | h <;> subst a
  · rw [remaining_same, hflip, Gtrans, if_pos rfl]
    change _ = Gs x y * _
    unfold Gs
    ring
  · rw [hflip, Gtrans, if_neg (other_ne b)]
    change _ = Gf x y * _
    unfold Gf
    ring

private theorem remaining_product (a : Bit) (w : List Bit) :
    remaining a w = (((a :: w).zip w).map (fun p => Gtrans p.1 p.2)).prod * Ttail x y := by
  induction w generalizing a with
  | nil => simpa using remaining_nil a
  | cons b w ih => rw [remaining_next, ih b, List.zip_cons_cons, List.map_cons, List.prod_cons, mul_assoc]

private theorem initial_words (w : List Bit) (d r : ℕ) :
    ((U ((0 :: w).length + d) r).filter (fun c => (0 :: w).Sublist c)) =
    (match r with
     | 0 => ∅
     | s + 1 => (words 0 w (w.length + d) s).map (consEmb 0)) := by
  classical
  ext c
  cases c with
  | nil => cases r <;> simp [U, mem_binWords, Nat.succ_add]
  | cons b c =>
    by_cases h : b = 0
    · subst b
      cases r <;>
        simp [U, mem_binWords, mem_words, runs_cons, List.cons_sublist_cons, Nat.succ_add, and_assoc]
    · cases r <;> simp [U, h, Ne.symm h]

private theorem initial_series (w : List Bit) : Fw (0 :: w) = y * remaining 0 w := by
  classical
  apply coeff_ext
  intro d r
  rw [coeff_y]
  change (↑((U ((0 :: w).length + d) (mono2 d r 1)).filter
    (fun c => (0 :: w).Sublist c)).card : ℚ) = _
  rw [mono2_one]
  change (↑((U ((0 :: w).length + mono2 d r 0) r).filter
    (fun c => (0 :: w).Sublist c)).card : ℚ) = _
  rw [mono2_zero, initial_words]
  cases r <;> simp [coeff_remaining]

end DeletionCodeRates.Levenshtein

theorem solution (w : List (Fin 2)) (hw : w.head? = some 0) :
    Fw w = X 1 * ((w.zip w.tail).map (fun p => Gtrans p.1 p.2)).prod * Ttail (X 0) (X 1) := by
  cases w with
  | nil => simp at hw
  | cons a w =>
    have h : a = 0 := by simpa using hw
    subst a
    rw [initial_series, remaining_product, ← mul_assoc]
    rfl
