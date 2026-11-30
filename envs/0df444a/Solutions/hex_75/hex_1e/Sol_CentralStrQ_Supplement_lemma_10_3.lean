-- Prove2me | solution 1 for CentralStrQ.Supplement.lemma_10_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:45:55.634136+00:00
-- url     : https://prove2.me/submissions/98c5e6f1-7549-48c9-b6ec-3f7035793f46

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_40.hex_51.Def_CentralStrQ_PLCPBitvector

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CentralStrQ

section Lex
variable {α : Type} [LinearOrder α]

@[simp] theorem lcp_nil_left (Y : List α) : lcp [] Y = 0 := by cases Y <;> rfl
@[simp] theorem lcp_nil_right (X : List α) : lcp X [] = 0 := by cases X <;> rfl
theorem lcp_cons_cons (a b : α) (as bs : List α) :
    lcp (a :: as) (b :: bs) = if a = b then lcp as bs + 1 else 0 := rfl

theorem lcp_comm : ∀ (X Y : List α), lcp X Y = lcp Y X
  | [], Y => by simp
  | a :: as, [] => by simp
  | a :: as, b :: bs => by
    simp only [lcp_cons_cons, lcp_comm as bs]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]

theorem lcp_le_length_left : ∀ (X Y : List α), lcp X Y ≤ X.length
  | [], Y => by simp
  | a :: as, [] => by simp
  | a :: as, b :: bs => by
    rw [lcp_cons_cons]; split_ifs
    · have := lcp_le_length_left as bs; simp; omega
    · simp

theorem lcp_le_length_right (X Y : List α) : lcp X Y ≤ Y.length := by
  rw [lcp_comm]; exact lcp_le_length_left Y X

@[simp] theorem lcp_self : ∀ (X : List α), lcp X X = X.length
  | [] => by simp
  | a :: as => by simp [lcp_cons_cons, lcp_self as]

theorem le_lcp_iff : ∀ (X Y : List α) (k : ℕ),
    k ≤ lcp X Y ↔ k ≤ X.length ∧ k ≤ Y.length ∧ X.take k = Y.take k
  | [], Y, k => by simp; intro h; subst h; simp
  | a :: as, [], k => by simp; intro h; subst h; simp
  | a :: as, b :: bs, 0 => by simp
  | a :: as, b :: bs, k + 1 => by
    rw [lcp_cons_cons]
    by_cases h : a = b
    · subst h; simp [le_lcp_iff as bs k]
    · simp [h]

theorem take_lcp (X Y : List α) : X.take (lcp X Y) = Y.take (lcp X Y) :=
  ((le_lcp_iff X Y _).1 le_rfl).2.2

theorem lcp_eq_length_left_iff (X Y : List α) : lcp X Y = X.length ↔ X <+: Y := by
  constructor
  · intro h
    have := ((le_lcp_iff X Y X.length).1 (by omega))
    rw [List.take_length] at this
    rw [this.2.2]; exact List.take_prefix _ _
  · intro h
    apply le_antisymm (lcp_le_length_left X Y)
    rw [le_lcp_iff]
    refine ⟨le_rfl, h.length_le, ?_⟩
    obtain ⟨t, rfl⟩ := h; simp

theorem lcp_eq_length_right_iff (X Y : List α) : lcp X Y = Y.length ↔ Y <+: X := by
  rw [lcp_comm]; exact lcp_eq_length_left_iff Y X

theorem cons_le_cons' {a b : α} {as bs : List α} :
    a :: as ≤ b :: bs ↔ a < b ∨ a = b ∧ as ≤ bs := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, List.cons_lt_cons_iff]
  constructor
  · rintro ((h | ⟨rfl, h⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨rfl, Or.inl h⟩
    · cases h; exact Or.inr ⟨rfl, Or.inr rfl⟩
  · rintro (h | ⟨rfl, h | rfl⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨rfl, h⟩)
    · exact Or.inr rfl

theorem nil_le' (X : List α) : ([] : List α) ≤ X := by
  cases X with
  | nil => exact le_rfl
  | cons a as => exact le_of_lt (List.nil_lt_cons a as)

theorem prefix_le : ∀ {X Y : List α}, X <+: Y → X ≤ Y
  | [], Y, _ => nil_le' Y
  | a :: as, [], h => absurd h.length_le (by simp)
  | a :: as, b :: bs, h => by
    rw [List.cons_prefix_cons] at h
    rw [cons_le_cons']; exact Or.inr ⟨h.1, prefix_le h.2⟩

theorem lcp_lt_length_right_of_lt {X Y : List α} (h : X < Y) : lcp X Y < Y.length := by
  rcases lt_or_eq_of_le (lcp_le_length_right X Y) with h' | h'
  · exact h'
  · exact absurd h (not_lt.2 (prefix_le ((lcp_eq_length_right_iff X Y).1 h')))

theorem lcp_triple : ∀ {X Y Z : List α}, X ≤ Y → Y ≤ Z → lcp X Z = min (lcp X Y) (lcp Y Z)
  | [], Y, Z, _, _ => by simp
  | a :: as, [], Z, h, _ => absurd h (not_le.2 (List.nil_lt_cons a as))
  | a :: as, b :: bs, [], _, h => absurd h (not_le.2 (List.nil_lt_cons b bs))
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    rw [cons_le_cons'] at h1 h2
    simp only [lcp_cons_cons]
    rcases h1 with h1 | ⟨rfl, h1⟩
    · rw [if_neg (ne_of_lt h1)]
      rcases h2 with h2 | ⟨rfl, _⟩
      · rw [if_neg (ne_of_lt (h1.trans h2))]; simp
      · rw [if_neg (ne_of_lt h1)]; simp
    · rcases h2 with h2 | ⟨rfl, h2⟩
      · rw [if_neg (ne_of_lt h2)]; simp [ne_of_lt h2]
      · simp [lcp_triple h1 h2]

theorem lcp_le_of_le_of_le {X Y Z : List α} (h1 : X ≤ Y) (h2 : Y ≤ Z) : lcp X Z ≤ lcp Y Z := by
  rw [lcp_triple h1 h2]; exact min_le_right _ _

theorem lcp_le_of_le_of_le' {X Y Z : List α} (h1 : X ≤ Y) (h2 : Y ≤ Z) : lcp X Z ≤ lcp X Y := by
  rw [lcp_triple h1 h2]; exact min_le_left _ _

end Lex

section SA
variable {α : Type} [LinearOrder α]

theorem suffix_length (T : List α) (j : ℕ) : (suffix T j).length = T.length - (j - 1) := by
  simp [suffix]

theorem suffix_cons (T : List α) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ T.length) :
    suffix T j = T[j - 1]'(by omega) :: suffix T (j + 1) := by
  unfold suffix
  rw [List.drop_eq_getElem_cons (by omega)]
  congr 2; omega

theorem suffix_eq_nil (T : List α) {j : ℕ} (h : T.length < j) : suffix T j = [] := by
  unfold suffix; simp; omega

theorem suffix_ne_nil (T : List α) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ T.length) : suffix T j ≠ [] := by
  rw [suffix_cons T h1 h2]; simp

theorem suffix_inj {T : List α} {i j : ℕ} (hi : 1 ≤ i) (hi' : i ≤ T.length + 1) (hj : 1 ≤ j)
    (hj' : j ≤ T.length + 1) (h : suffix T i = suffix T j) : i = j := by
  have := congrArg List.length h; simp only [suffix_length] at this; omega

theorem LCE_def (T : List α) (i j : ℕ) : LCE T i j = lcp (suffix T i) (suffix T j) := rfl

theorem LCE_comm (T : List α) (i j : ℕ) : LCE T i j = LCE T j i := lcp_comm _ _

theorem LCE_cons (T : List α) {i j : ℕ} (hi : 1 ≤ i) (hi' : i ≤ T.length) (hj : 1 ≤ j)
    (hj' : j ≤ T.length) :
    LCE T i j = if T[i - 1]'(by omega) = T[j - 1]'(by omega) then LCE T (i + 1) (j + 1) + 1
      else 0 := by
  rw [LCE_def, suffix_cons T hi hi', suffix_cons T hj hj', lcp_cons_cons]; rfl

theorem LCE_succ (T : List α) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : 1 ≤ LCE T i j) :
    LCE T (i + 1) (j + 1) = LCE T i j - 1 := by
  have hi' : i ≤ T.length := by
    by_contra hc; rw [LCE_def, suffix_eq_nil T (by omega)] at h; simp at h
  have hj' : j ≤ T.length := by
    by_contra hc; rw [LCE_def, suffix_eq_nil T (j := j) (by omega)] at h; simp at h
  rw [LCE_cons T hi hi' hj hj'] at h ⊢
  split_ifs at h ⊢ <;> simp_all

theorem LCE_le (T : List α) (i j : ℕ) : LCE T i j ≤ T.length - (j - 1) := by
  rw [LCE_def, ← suffix_length]; exact lcp_le_length_right _ _

theorem rangeBeg_suffix (T : List α) (j : ℕ) :
    rangeBeg (suffix T j) T = ((Finset.Icc 1 T.length).filter fun p => suffix T p < suffix T j).card :=
  rfl

theorem ISA_eq (T : List α) (j : ℕ) :
    ISA T j = 1 + ((Finset.Icc 1 T.length).filter fun p => suffix T p < suffix T j).card := rfl

theorem one_le_ISA (T : List α) (j : ℕ) : 1 ≤ ISA T j := by rw [ISA_eq]; omega

theorem ISA_le (T : List α) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length) : ISA T j ≤ T.length := by
  rw [ISA_eq]
  have : ((Finset.Icc 1 T.length).filter fun p => suffix T p < suffix T j) ⊆
      (Finset.Icc 1 T.length).erase j := by
    intro p hp; simp only [Finset.mem_filter] at hp
    refine Finset.mem_erase.2 ⟨?_, hp.1⟩
    rintro rfl; exact lt_irrefl _ hp.2
  have h2 := Finset.card_le_card this
  rw [Finset.card_erase_of_mem hj] at h2; simp at h2 hj; omega

theorem ISA_mem (T : List α) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length) :
    ISA T j ∈ Finset.Icc 1 T.length :=
  Finset.mem_Icc.2 ⟨one_le_ISA T j, ISA_le T hj⟩

theorem ISA_lt_ISA (T : List α) {i j : ℕ} (hi : i ∈ Finset.Icc 1 T.length)
    (h : suffix T i < suffix T j) : ISA T i < ISA T j := by
  rw [ISA_eq, ISA_eq]
  have : ((Finset.Icc 1 T.length).filter fun p => suffix T p < suffix T i) ⊂
      ((Finset.Icc 1 T.length).filter fun p => suffix T p < suffix T j) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, Finset.mem_filter.2 ⟨hi, h⟩, ?_⟩
      simp
    · intro p hp; simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.trans h⟩
  have := Finset.card_lt_card this; omega

theorem ISA_lt_iff (T : List α) {i j : ℕ} (hi : i ∈ Finset.Icc 1 T.length)
    (hj : j ∈ Finset.Icc 1 T.length) : ISA T i < ISA T j ↔ suffix T i < suffix T j := by
  refine ⟨fun h => ?_, ISA_lt_ISA T hi⟩
  rcases lt_trichotomy (suffix T i) (suffix T j) with h' | h' | h'
  · exact h'
  · simp at hi hj
    have := suffix_inj (by omega) (by omega) (by omega) (by omega) h'; subst this
    exact absurd h (lt_irrefl _)
  · exact absurd (ISA_lt_ISA T hj h') (by omega)

theorem ISA_le_iff (T : List α) {i j : ℕ} (hi : i ∈ Finset.Icc 1 T.length)
    (hj : j ∈ Finset.Icc 1 T.length) : ISA T i ≤ ISA T j ↔ suffix T i ≤ suffix T j := by
  rw [← not_lt, ← not_lt, ISA_lt_iff T hj hi]

theorem ISA_inj (T : List α) {i j : ℕ} (hi : i ∈ Finset.Icc 1 T.length)
    (hj : j ∈ Finset.Icc 1 T.length) (h : ISA T i = ISA T j) : i = j := by
  have h1 := (ISA_le_iff T hi hj).1 h.le
  have h2 := (ISA_le_iff T hj hi).1 h.ge
  simp at hi hj
  exact suffix_inj (by omega) (by omega) (by omega) (by omega) (le_antisymm h1 h2)

theorem ISA_surj (T : List α) {i : ℕ} (hi : i ∈ Finset.Icc 1 T.length) :
    ∃ j ∈ Finset.Icc 1 T.length, ISA T j = i := by
  have hsub : (Finset.Icc 1 T.length).image (ISA T) ⊆ Finset.Icc 1 T.length := by
    intro x hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx; exact ISA_mem T hj
  have hcard : ((Finset.Icc 1 T.length).image (ISA T)).card = (Finset.Icc 1 T.length).card :=
    Finset.card_image_of_injOn (fun a ha b hb h => ISA_inj T ha hb h)
  have := Finset.eq_of_subset_of_card_le hsub hcard.ge
  rw [← this] at hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
  exact ⟨j, hj, rfl⟩

theorem SA_spec (T : List α) {i : ℕ} (hi : i ∈ Finset.Icc 1 T.length) :
    SA T i ∈ Finset.Icc 1 T.length ∧ ISA T (SA T i) = i := by
  obtain ⟨j, hj, hji⟩ := ISA_surj T hi
  have hsome : ((List.range' 1 T.length).find? fun j => ISA T j == i).isSome := by
    rw [List.find?_isSome]
    refine ⟨j, ?_, by simp [hji]⟩
    simp [List.mem_range'] at hj ⊢; exact ⟨j - 1, by omega, by omega⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hsome
  have h1 := List.find?_some hx
  have h2 := List.mem_of_find?_eq_some hx
  unfold SA; rw [hx]
  simp [List.mem_range'] at h1 h2 ⊢
  exact ⟨⟨by omega, by omega⟩, h1⟩

theorem SA_mem (T : List α) {i : ℕ} (hi : i ∈ Finset.Icc 1 T.length) :
    SA T i ∈ Finset.Icc 1 T.length := (SA_spec T hi).1

theorem ISA_SA (T : List α) {i : ℕ} (hi : i ∈ Finset.Icc 1 T.length) : ISA T (SA T i) = i :=
  (SA_spec T hi).2

theorem SA_ISA (T : List α) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length) : SA T (ISA T j) = j :=
  ISA_inj T (SA_mem T (ISA_mem T hj)) hj (ISA_SA T (ISA_mem T hj))

theorem SA_lt_iff (T : List α) {i i' : ℕ} (hi : i ∈ Finset.Icc 1 T.length)
    (hi' : i' ∈ Finset.Icc 1 T.length) : i < i' ↔ suffix T (SA T i) < suffix T (SA T i') := by
  rw [← ISA_lt_iff T (SA_mem T hi) (SA_mem T hi'), ISA_SA T hi, ISA_SA T hi']

theorem SA_inj (T : List α) {i i' : ℕ} (hi : i ∈ Finset.Icc 1 T.length)
    (hi' : i' ∈ Finset.Icc 1 T.length) (h : SA T i = SA T i') : i = i' := by
  rw [← ISA_SA T hi, ← ISA_SA T hi', h]

theorem ISA_eq_one_iff (T : List α) (j : ℕ) :
    ISA T j = 1 ↔ ∀ p ∈ Finset.Icc 1 T.length, ¬ suffix T p < suffix T j := by
  rw [ISA_eq]
  constructor
  · intro h p hp hlt
    have : ((Finset.Icc 1 T.length).filter fun p => suffix T p < suffix T j).card = 0 := by omega
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
    exact this hp hlt
  · intro h
    have : ((Finset.Icc 1 T.length).filter fun p => suffix T p < suffix T j) = ∅ :=
      Finset.filter_eq_empty_iff.2 h
    rw [this]; simp

def phi (T : List α) (j : ℕ) : ℕ := SA T (ISA T j - 1)

theorem PLCP_eq (T : List α) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length) :
    PLCP T j = if ISA T j = 1 then 0 else LCE T (phi T j) j := by
  unfold PLCP LCP phi
  have := one_le_ISA T j
  by_cases h : ISA T j = 1
  · simp [h]
  · rw [if_neg (by omega), if_neg h, SA_ISA T hj]

theorem phi_spec (T : List α) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length) (h : ISA T j ≠ 1) :
    phi T j ∈ Finset.Icc 1 T.length ∧ suffix T (phi T j) < suffix T j ∧
      ∀ p ∈ Finset.Icc 1 T.length, suffix T p < suffix T j → suffix T p ≤ suffix T (phi T j) := by
  have h1 := one_le_ISA T j
  have h2 := ISA_le T hj
  have hm : ISA T j - 1 ∈ Finset.Icc 1 T.length := by simp; omega
  have hpm := SA_mem T hm
  refine ⟨hpm, ?_, ?_⟩
  · rw [phi, ← ISA_lt_iff T hpm hj, ISA_SA T hm]; omega
  · intro p hp hlt
    rw [phi, ← ISA_le_iff T hp hpm, ISA_SA T hm]
    have := (ISA_lt_iff T hp hj).2 hlt; omega

theorem phi_eq_of_pred (T : List α) {j p : ℕ} (hj : j ∈ Finset.Icc 1 T.length)
    (hp : p ∈ Finset.Icc 1 T.length) (hlt : suffix T p < suffix T j)
    (hmax : ∀ q ∈ Finset.Icc 1 T.length, suffix T q < suffix T j → suffix T q ≤ suffix T p) :
    ISA T j ≠ 1 ∧ phi T j = p := by
  have hne : ISA T j ≠ 1 := fun h => (ISA_eq_one_iff T j).1 h p hp hlt
  obtain ⟨h1, h2, h3⟩ := phi_spec T hj hne
  refine ⟨hne, ?_⟩
  have e := le_antisymm (hmax _ h1 h2) (h3 p hp hlt)
  simp at h1 hp
  exact suffix_inj (by omega) (by omega) (by omega) (by omega) e

theorem PLCP_eq_of_pred (T : List α) {j p : ℕ} (hj : j ∈ Finset.Icc 1 T.length)
    (hp : p ∈ Finset.Icc 1 T.length) (hlt : suffix T p < suffix T j)
    (hmax : ∀ q ∈ Finset.Icc 1 T.length, suffix T q < suffix T j → suffix T q ≤ suffix T p) :
    PLCP T j = LCE T p j := by
  obtain ⟨hne, he⟩ := phi_eq_of_pred T hj hp hlt hmax
  rw [PLCP_eq T hj, if_neg hne, he]

theorem PLCP_eq_zero_of_ISA_one (T : List α) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length)
    (h : ISA T j = 1) : PLCP T j = 0 := by
  rw [PLCP_eq T hj, if_pos h]

theorem LCE_le_PLCP (T : List α) {j p : ℕ} (hj : j ∈ Finset.Icc 1 T.length)
    (hp : p ∈ Finset.Icc 1 T.length) (hlt : suffix T p < suffix T j) :
    LCE T p j ≤ PLCP T j := by
  have hne : ISA T j ≠ 1 := fun h => (ISA_eq_one_iff T j).1 h p hp hlt
  obtain ⟨_, h2, h3⟩ := phi_spec T hj hne
  rw [PLCP_eq T hj, if_neg hne]
  exact lcp_le_of_le_of_le (h3 p hp hlt) (le_of_lt h2)

theorem PLCP_eq_sup (T : List α) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length) :
    PLCP T j = ((Finset.Icc 1 T.length).filter fun p => suffix T p < suffix T j).sup
      (fun p => LCE T p j) := by
  apply le_antisymm
  · by_cases h : ISA T j = 1
    · rw [PLCP_eq_zero_of_ISA_one T hj h]; exact Nat.zero_le _
    · obtain ⟨h1, h2, _⟩ := phi_spec T hj h
      rw [PLCP_eq T hj, if_neg h]
      exact Finset.le_sup (f := fun p => LCE T p j) (Finset.mem_filter.2 ⟨h1, h2⟩)
  · apply Finset.sup_le
    intro p hp; simp only [Finset.mem_filter] at hp
    exact LCE_le_PLCP T hj hp.1 hp.2

theorem PLCP_add_le (T : List α) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length) :
    j + PLCP T j ≤ T.length := by
  by_cases h : ISA T j = 1
  · rw [PLCP_eq_zero_of_ISA_one T hj h]; simp at hj; omega
  · obtain ⟨_, h2, _⟩ := phi_spec T hj h
    rw [PLCP_eq T hj, if_neg h]
    have := lcp_lt_length_right_of_lt h2
    rw [suffix_length] at this; rw [LCE_def]; simp at hj; omega

end SA

section PLCPProps
variable {α : Type} [LinearOrder α]

theorem pred_extend (T : List α) {p j : ℕ} (hp2 : 2 ≤ p) (hpn : p ≤ T.length) (hj2 : 2 ≤ j)
    (hjn : j ≤ T.length) (hlt : suffix T p < suffix T j)
    (hmax : ∀ q ∈ Finset.Icc 1 T.length, suffix T q < suffix T j → suffix T q ≤ suffix T p)
    (hc : T[p - 2]? = T[j - 2]?) :
    suffix T (p - 1) < suffix T (j - 1) ∧
      (∀ q ∈ Finset.Icc 1 T.length, suffix T q < suffix T (j - 1) → suffix T q ≤ suffix T (p - 1)) ∧
      PLCP T (j - 1) = PLCP T j + 1 := by
  have ep := suffix_cons T (j := p - 1) (by omega) (by omega)
  have ej := suffix_cons T (j := j - 1) (by omega) (by omega)
  rw [show p - 1 + 1 = p by omega] at ep
  rw [show j - 1 + 1 = j by omega] at ej
  have hc' : T[p - 1 - 1]'(by omega) = T[j - 1 - 1]'(by omega) := by
    have h1 : T[p - 1 - 1]? = T[j - 1 - 1]? := by
      rwa [show p - 1 - 1 = p - 2 by omega, show j - 1 - 1 = j - 2 by omega]
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
    exact Option.some.inj h1
  have hlt' : suffix T (p - 1) < suffix T (j - 1) := by
    rw [ep, ej, List.cons_lt_cons_iff]; exact Or.inr ⟨hc', hlt⟩
  have hmax' : ∀ q ∈ Finset.Icc 1 T.length, suffix T q < suffix T (j - 1) →
      suffix T q ≤ suffix T (p - 1) := by
    intro q hq hqlt
    have hq' := Finset.mem_Icc.1 hq
    have eq := suffix_cons T (j := q) hq'.1 hq'.2
    rw [eq, ej, List.cons_lt_cons_iff] at hqlt
    rw [eq, ep, cons_le_cons']
    rcases hqlt with h | ⟨h1, h2⟩
    · exact Or.inl (by rw [hc']; exact h)
    · refine Or.inr ⟨by rw [hc']; exact h1, ?_⟩
      by_cases hqn : q + 1 ≤ T.length
      · exact hmax (q + 1) (by simp; omega) h2
      · rw [suffix_eq_nil T (by omega)]; exact nil_le' _
  refine ⟨hlt', hmax', ?_⟩
  rw [PLCP_eq_of_pred T (by simp; omega) (by simp; omega) hlt' hmax',
    PLCP_eq_of_pred T (by simp; omega) (by simp; omega) hlt hmax,
    LCE_cons T (by omega) (by omega) (by omega) (by omega), if_pos hc',
    show p - 1 + 1 = p by omega, show j - 1 + 1 = j by omega]

theorem PLCP_pred_le (T : List α) {j : ℕ} (hj : 2 ≤ j) (hjn : j ≤ T.length) :
    PLCP T (j - 1) ≤ PLCP T j + 1 := by
  have hj' : j - 1 ∈ Finset.Icc 1 T.length := by simp; omega
  by_cases h : ISA T (j - 1) = 1
  · rw [PLCP_eq_zero_of_ISA_one T hj' h]; omega
  obtain ⟨hp, hlt, _⟩ := phi_spec T hj' h
  set p := phi T (j - 1) with hpdef
  rw [PLCP_eq T hj', if_neg h, ← hpdef]
  by_cases h0 : LCE T p (j - 1) ≤ 1
  · omega
  have hp' := Finset.mem_Icc.1 hp
  have hs := LCE_succ T (i := p) (j := j - 1) hp'.1 (by omega) (by omega)
  rw [show j - 1 + 1 = j by omega] at hs
  have hpn : p + 1 ≤ T.length := by
    by_contra hc
    rw [LCE_def, suffix_eq_nil T (j := p + 1) (by omega)] at hs; simp at hs; omega
  have ep := suffix_cons T (j := p) hp'.1 hp'.2
  have ej := suffix_cons T (j := j - 1) (by omega) (by omega)
  rw [show j - 1 + 1 = j by omega] at ej
  have hhead : T[p - 1]'(by omega) = T[j - 1 - 1]'(by omega) := by
    have := LCE_cons T (i := p) (j := j - 1) hp'.1 hp'.2 (by omega) (by omega)
    split_ifs at this with hh
    · exact hh
    · omega
  have hlt2 : suffix T (p + 1) < suffix T j := by
    rw [ep, ej, List.cons_lt_cons_iff] at hlt
    rcases hlt with hh | hh
    · exact absurd hhead (ne_of_lt hh)
    · exact hh.2
  have := LCE_le_PLCP T (j := j) (p := p + 1) (by simp; omega) (by simp; omega) hlt2
  omega

theorem mark_strictMono (T : List α) {j j' : ℕ} (hj : 1 ≤ j) (hjj : j < j') (hj' : j' ≤ T.length) :
    2 * j + PLCP T j < 2 * j' + PLCP T j' := by
  induction j' with
  | zero => omega
  | succ k ih =>
    have h3 := PLCP_pred_le T (j := k + 1) (by omega) hj'
    rw [show k + 1 - 1 = k by omega] at h3
    rcases Nat.lt_or_ge j k with h | h
    · have := ih h (by omega); omega
    · have : j = k := by omega
      subst this; omega

theorem mark_le (T : List α) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length) :
    2 * j + PLCP T j ≤ 2 * T.length := by
  have := PLCP_add_le T hj; simp at hj; omega

theorem occurrences_plcpBits (T : List α) :
    occurrences (plcpBits T) true = (List.range' 1 T.length).map fun j => 2 * j + PLCP T j := by
  have hlen : (plcpBits T).length = 2 * T.length := by simp [plcpBits]
  unfold occurrences
  rw [hlen]
  have hf : (List.range' 1 (2 * T.length)).filter (fun i => (plcpBits T)[i - 1]? = some true) =
      (List.range' 1 (2 * T.length)).filter
        (fun x => (List.range' 1 T.length).any fun j => 2 * j + PLCP T j == x) := by
    apply List.filter_congr
    intro x hx
    rw [List.mem_range'] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [show 1 + 1 * i - 1 = i by omega]; unfold plcpBits
    rw [List.getElem?_map, List.getElem?_range' (by omega), Nat.one_mul]
    simp only [Option.map_some, Option.some.injEq, Function.comp_apply]
    generalize ((List.range' 1 T.length).any fun j => 2 * j + PLCP T j == 1 + i) = b
    cases b <;> rfl
  rw [hf]
  apply List.Perm.eq_of_pairwise (le := fun a b : ℕ => a < b)
  · intro a b _ _ h1 h2; omega
  · exact (List.pairwise_lt_range' (s := 1) (n := 2 * T.length)).filter _
  · rw [List.pairwise_map]
    have := List.pairwise_lt_range' (s := 1) (n := T.length)
    refine this.imp_of_mem ?_
    intro a b ha hb hab
    rw [List.mem_range'] at ha hb
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨i', hi', rfl⟩ := hb
    exact mark_strictMono T (by omega) hab (by omega)
  · rw [List.perm_ext_iff_of_nodup]
    · intro x
      simp only [List.mem_filter, List.mem_map, List.any_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨_, j, hj, hx⟩; exact ⟨j, hj, hx⟩
      · rintro ⟨j, hj, rfl⟩
        refine ⟨?_, j, hj, rfl⟩
        rw [List.mem_range'] at hj ⊢
        obtain ⟨i, hi, rfl⟩ := hj
        have := mark_le T (j := 1 + i) (by simp; omega)
        exact ⟨2 * (1 + i) + PLCP T (1 + i) - 1, by omega, by simp; omega⟩
    · exact ((List.pairwise_lt_range' (s := 1) (n := 2 * T.length)).filter _).imp Nat.ne_of_lt
    · rw [List.nodup_map_iff_inj_on (List.nodup_range')]
      intro a ha b hb hab
      rw [List.mem_range'] at ha hb
      obtain ⟨i, hi, rfl⟩ := ha
      obtain ⟨i', hi', rfl⟩ := hb
      rcases lt_trichotomy (1 + i) (1 + i') with h | h | h
      · have := mark_strictMono T (by omega) h (by omega); simp at hab; omega
      · omega
      · have := mark_strictMono T (by omega) h (by omega); simp at hab; omega

theorem count_true_plcpBits (T : List α) : (plcpBits T).count true = T.length := by
  have : (plcpBits T).count true = (occurrences (plcpBits T) true).length := by
    unfold occurrences
    rw [List.count_eq_countP, List.countP_eq_length_filter]
    have hlen : (plcpBits T).length = 2 * T.length := by simp [plcpBits]
    rw [hlen]
    unfold plcpBits
    rw [List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro x hx
    rw [List.mem_range'] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [show 1 + 1 * i - 1 = i by omega]
    rw [List.getElem?_map, List.getElem?_range' (by omega), Nat.one_mul]
    simp only [Option.map_some, Option.some.injEq, Function.comp_apply]
    generalize ((List.range' 1 T.length).any fun j => 2 * j + PLCP T j == 1 + i) = b
    cases b <;> rfl
  rw [this, occurrences_plcpBits]; simp

theorem select_plcpBits (T : List α) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ T.length) :
    select (plcpBits T) j true = ((2 * j + PLCP T j : ℕ) : ℕ∞) := by
  unfold select
  rw [dif_pos (by rw [occurrences_plcpBits]; simp; omega)]
  congr 1
  simp only [occurrences_plcpBits, List.getElem_map, List.getElem_range']
  congr 2 <;> omega

end PLCPProps

section Increase

def incZ (X : List ℕ) : List ℕ := X.map (· + 1) ++ [0]

theorem incZ_lt_iff : ∀ (X Y : List ℕ), incZ X < incZ Y ↔ X < Y
  | [], [] => by simp [incZ]
  | [], b :: bs => by
    simp only [incZ, List.map_nil, List.nil_append, List.map_cons, List.cons_append]
    constructor
    · intro _; exact List.nil_lt_cons _ _
    · intro _; rw [List.cons_lt_cons_iff]; exact Or.inl (by omega)
  | a :: as, [] => by
    simp only [incZ, List.map_nil, List.nil_append, List.map_cons, List.cons_append]
    constructor
    · intro h; rw [List.cons_lt_cons_iff] at h; omega
    · intro h; exact absurd h (List.not_lt_nil _)
  | a :: as, b :: bs => by
    have ih := incZ_lt_iff as bs
    simp only [incZ, List.map_cons, List.cons_append] at ih ⊢
    rw [List.cons_lt_cons_iff, List.cons_lt_cons_iff, ih]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, h2⟩
    · rintro (h | ⟨rfl, h2⟩)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨rfl, h2⟩

theorem incZ_lcp : ∀ (X Y : List ℕ), X ≠ Y → lcp (incZ X) (incZ Y) = lcp X Y
  | [], [], h => absurd rfl h
  | [], b :: bs, _ => by simp [incZ, lcp_cons_cons]
  | a :: as, [], _ => by simp [incZ, lcp_cons_cons]
  | a :: as, b :: bs, h => by
    simp only [incZ, List.map_cons, List.cons_append, lcp_cons_cons]
    by_cases hab : a = b
    · subst hab
      have hne : as ≠ bs := fun e => h (by rw [e])
      have := incZ_lcp as bs hne
      simp only [incZ] at this
      simp [this]
    · simp [hab]

theorem suffix_incZ (T : List ℕ) {j : ℕ} (hj : j ≤ T.length + 1) :
    suffix (increase 1 T ++ [0]) j = incZ (suffix T j) := by
  unfold suffix incZ increase
  rw [List.drop_append_of_le_length (by simp; omega), List.map_drop]

theorem PLCP_increase (T : List ℕ) :
    (∀ j : ℕ, 1 ≤ j → j ≤ T.length → PLCP (increase 1 T ++ [0]) j = PLCP T j) ∧
    PLCP (increase 1 T ++ [0]) (T.length + 1) = 0 := by
  set T' := increase 1 T ++ [0] with hT'
  have hlen : T'.length = T.length + 1 := by simp [hT', increase]
  have hsuf : ∀ j, j ≤ T.length + 1 → suffix T' j = incZ (suffix T j) := fun j hj =>
    suffix_incZ T hj
  have hord : ∀ q j, q ∈ Finset.Icc 1 T'.length → j ∈ Finset.Icc 1 T'.length →
      (suffix T' q < suffix T' j ↔ suffix T q < suffix T j) := by
    intro q j hq hj; simp [hlen] at hq hj
    rw [hsuf q (by omega), hsuf j (by omega), incZ_lt_iff]
  have hlast : suffix T (T.length + 1) = [] := suffix_eq_nil T (by omega)
  refine ⟨?_, ?_⟩
  · intro j hj1 hjn
    have hjT : j ∈ Finset.Icc 1 T.length := by simp; omega
    have hjT' : j ∈ Finset.Icc 1 T'.length := by simp [hlen]; omega
    have hne : suffix T j ≠ [] := suffix_ne_nil T hj1 hjn
    by_cases h1 : ISA T j = 1
    · rw [PLCP_eq_zero_of_ISA_one T hjT h1]
      have hlt : suffix T (T.length + 1) < suffix T j := by
        rw [hlast]; obtain ⟨a, as, e⟩ := List.exists_cons_of_ne_nil hne; rw [e]
        exact List.nil_lt_cons _ _
      have hp : T.length + 1 ∈ Finset.Icc 1 T'.length := by simp [hlen]
      rw [PLCP_eq_of_pred T' hjT' hp ((hord _ _ hp hjT').2 hlt)]
      · rw [LCE_def, hsuf _ le_rfl, hsuf _ (by omega), incZ_lcp _ _ (by rw [hlast]; exact hne.symm),
          hlast, lcp_nil_left]
      · intro q hq hqlt
        rw [hord _ _ hq hjT'] at hqlt
        have hq' := Finset.mem_Icc.1 hq; rw [hlen] at hq'
        by_cases hqn : q ≤ T.length
        · exact absurd hqlt ((ISA_eq_one_iff T j).1 h1 q (by simp; omega))
        · rw [show q = T.length + 1 by omega]
    · obtain ⟨hp, hlt, hmax⟩ := phi_spec T hjT h1
      have hp' : phi T j ∈ Finset.Icc 1 T'.length := by simp [hlen] at hp ⊢; omega
      rw [PLCP_eq T hjT, if_neg h1, PLCP_eq_of_pred T' hjT' hp' ((hord _ _ hp' hjT').2 hlt)]
      · have hpj : suffix T (phi T j) ≠ suffix T j := ne_of_lt hlt
        rw [LCE_def, LCE_def, hsuf _ (by simp at hp; omega), hsuf _ (by omega), incZ_lcp _ _ hpj]
      · intro q hq hqlt
        rw [hord _ _ hq hjT'] at hqlt
        have hq' := Finset.mem_Icc.1 hq; rw [hlen] at hq'
        have hpT : phi T j ≤ T.length + 1 := by simp at hp; omega
        rw [hsuf q (by omega), hsuf _ hpT]
        rw [le_iff_lt_or_eq, incZ_lt_iff]
        by_cases hqn : q ≤ T.length
        · rcases lt_or_eq_of_le (hmax q (by simp; omega) hqlt) with h | h
          · exact Or.inl h
          · exact Or.inr (by rw [h])
        · rw [show q = T.length + 1 by omega, hlast]
          obtain ⟨a, as, e⟩ := List.exists_cons_of_ne_nil
            (suffix_ne_nil T (j := phi T j) (by simp at hp; omega) (by simp at hp; omega))
          rw [e]; exact Or.inl (List.nil_lt_cons _ _)
  · have hj : T.length + 1 ∈ Finset.Icc 1 T'.length := by simp [hlen]
    apply PLCP_eq_zero_of_ISA_one T' hj
    rw [ISA_eq_one_iff]
    intro p hp hlt
    rw [hord _ _ hp hj, hlast] at hlt
    exact List.not_lt_nil _ hlt

theorem plcpBits_increase (T : List ℕ) :
    plcpBits (increase 1 T ++ [0]) = plcpBits T ++ [false, true] := by
  obtain ⟨h1, h2⟩ := PLCP_increase T
  have h2' : PLCP (increase 1 T ++ [0]) (1 + 1 * T.length) = 0 := by
    rw [show 1 + 1 * T.length = T.length + 1 by ring]; exact h2
  have hlen : (increase 1 T ++ [0]).length = T.length + 1 := by simp [increase]
  unfold plcpBits
  rw [hlen, show 2 * (T.length + 1) = (2 * T.length + 1) + 1 by ring, List.range'_concat,
    List.range'_concat, List.range'_concat, List.map_append, List.map_append, List.append_assoc]
  congr 1
  · apply List.map_congr_left
    intro x hx
    rw [List.any_append]
    simp only [List.any_cons, List.any_nil, Bool.or_false, h2']
    have hx' : x ≤ 2 * T.length := by
      rw [List.mem_range'] at hx; omega
    rw [show (2 * (1 + 1 * T.length) + 0 == x) = false by simp; omega, Bool.or_false]
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    constructor <;> rintro ⟨j, hj, e⟩ <;> refine ⟨j, hj, ?_⟩ <;>
      (have hj' := List.mem_range'.1 hj; obtain ⟨i, hi, rfl⟩ := hj') <;>
      [rw [← h1 _ (by omega) (by omega)]; rw [h1 _ (by omega) (by omega)]] <;> exact e
  · simp only [List.map_cons, List.map_nil, List.any_append, List.any_cons, List.any_nil,
      Bool.or_false, h2']
    have hfalse : ((List.range' 1 T.length).any fun j =>
        2 * j + PLCP (increase 1 T ++ [0]) j == 1 + 1 * (2 * T.length)) = false := by
      rw [List.any_eq_false]
      intro j hj
      rw [List.mem_range'] at hj
      rw [h1 j (by omega) (by omega)]
      have := mark_le T (j := j) (by simp; omega)
      simp; omega
    have hfalse2 : ((List.range' 1 T.length).any fun j =>
        2 * j + PLCP (increase 1 T ++ [0]) j == 1 + 1 * (2 * T.length + 1)) = false := by
      rw [List.any_eq_false]
      intro j hj
      rw [List.mem_range'] at hj
      rw [h1 j (by omega) (by omega)]
      have := mark_le T (j := j) (by simp; omega)
      simp; omega
    rw [hfalse, hfalse2]
    simp
    omega

end Increase
end CentralStrQ

namespace CentralStrQ.L103

def cw (a : ℕ) : List ℕ := [0, 1, 1, 1, 0, a / 2, a % 2, 0]
def F (c : List ℕ) : List ℕ := (c.map cw).flatten

@[simp] theorem cw_length (a : ℕ) : (cw a).length = 8 := rfl
@[simp] theorem F_nil : F [] = [] := rfl
@[simp] theorem F_cons (a : ℕ) (c : List ℕ) : F (a :: c) = cw a ++ F c := rfl
@[simp] theorem F_append (a b : List ℕ) : F (a ++ b) = F a ++ F b := by simp [F]

theorem F_length : ∀ c : List ℕ, (F c).length = 8 * c.length
  | [] => rfl
  | a :: c => by simp [F_length c]; ring

theorem drop_flatten_uniform {β : Type} (d : ℕ) : ∀ (L : List (List β)) (j : ℕ),
    (∀ x ∈ L, x.length = d) → L.flatten.drop (d * j) = (L.drop j).flatten
  | L, 0, _ => by simp
  | [], j + 1, _ => by simp
  | x :: L, j + 1, h => by
    have hx : x.length = d := h x (by simp)
    rw [List.flatten_cons, List.drop_succ_cons, show d * (j + 1) = x.length + d * j by rw [hx]; ring,
      List.drop_append]
    simp only [List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append, Nat.add_sub_cancel_left]
    exact drop_flatten_uniform d L j (fun y hy => h y (by simp [hy]))

theorem take_flatten_uniform {β : Type} (d : ℕ) : ∀ (L : List (List β)) (j : ℕ),
    (∀ x ∈ L, x.length = d) → L.flatten.take (d * j) = (L.take j).flatten
  | L, 0, _ => by simp
  | [], j + 1, _ => by simp
  | x :: L, j + 1, h => by
    have hx : x.length = d := h x (by simp)
    rw [List.flatten_cons, List.take_succ_cons, show d * (j + 1) = x.length + d * j by rw [hx]; ring,
      List.take_append]
    simp only [List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.flatten_cons]
    rw [take_flatten_uniform d L j (fun y hy => h y (by simp [hy]))]

theorem length_flatten_uniform {β : Type} (d : ℕ) : ∀ (L : List (List β)),
    (∀ x ∈ L, x.length = d) → L.flatten.length = d * L.length
  | [], _ => by simp
  | x :: L, h => by
    rw [List.flatten_cons, List.length_append, h x (by simp),
      length_flatten_uniform d L (fun y hy => h y (by simp [hy]))]; simp; ring

theorem F_drop (c : List ℕ) (j : ℕ) : (F c).drop (8 * j) = F (c.drop j) := by
  unfold F; rw [drop_flatten_uniform 8 _ j (by simp), List.map_drop]

theorem F_take (c : List ℕ) (j : ℕ) : (F c).take (8 * j) = F (c.take j) := by
  unfold F; rw [take_flatten_uniform 8 _ j (by simp), List.map_take]

theorem cw_inj {a b : ℕ} (h : cw a = cw b) : a = b := by
  simp [cw] at h; omega

theorem F_inj : ∀ {a b : List ℕ}, F a = F b → a = b
  | [], [], _ => rfl
  | [], b :: bs, h => by simp [cw] at h
  | a :: as, [], h => by simp [cw] at h
  | a :: as, b :: bs, h => by
    simp only [F_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    rw [cw_inj h1, F_inj h2]

theorem lcp_append_self {α : Type} [LinearOrder α] (Z A B : List α) : Z.length ≤ lcp (Z ++ A) (Z ++ B) := by
  rw [le_lcp_iff]; simp

theorem lt_append_left {α : Type} [LinearOrder α] {A B : List α} (h : A < B) : ∀ Z : List α, Z ++ A < Z ++ B
  | [] => h
  | z :: Z => by
    simp only [List.cons_append, List.cons_lt_cons_iff]
    simpa using lt_append_left h Z

theorem PLCP_ge_iff (U : List ℕ) {j L : ℕ} (hj : j ∈ Finset.Icc 1 U.length) (hL : 1 ≤ L) :
    L ≤ PLCP U j ↔ ∃ p ∈ Finset.Icc 1 U.length, suffix U p < suffix U j ∧ L ≤ LCE U p j := by
  rw [PLCP_eq_sup U hj, Finset.le_sup_iff (by simp; omega)]
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, h3⟩; exact ⟨p, h1, h2, h3⟩
  · rintro ⟨p, h1, h2, h3⟩; exact ⟨p, ⟨h1, h2⟩, h3⟩

theorem align (c : List ℕ) (hc : ∀ a ∈ c, a < 4) (q : ℕ)
    (h : ((F c).drop q).take 5 = [0, 1, 1, 1, 0]) : q % 8 = 0 ∧ q / 8 < c.length := by
  have hq : q = 8 * (q / 8) + q % 8 := (Nat.div_add_mod q 8).symm
  have hd : (F c).drop q = ((F c).drop (8 * (q / 8))).drop (q % 8) := by
    rw [List.drop_drop, ← hq]
  rw [hd, F_drop] at h
  rcases hcj : c.drop (q / 8) with _ | ⟨a, c'⟩
  · rw [hcj] at h; simp at h
  have ha : a < 4 := hc a (List.mem_of_mem_drop (by rw [hcj]; simp))
  have hlen : q / 8 < c.length := by
    by_contra hh; rw [List.drop_eq_nil_of_le (by omega)] at hcj; simp at hcj
  refine ⟨?_, hlen⟩
  rw [hcj, F_cons, List.drop_append_of_le_length (by simp; omega)] at h
  have hr : q % 8 < 8 := Nat.mod_lt _ (by norm_num)
  by_contra hr0
  rcases hc' : c' with _ | ⟨b, c''⟩
  · rw [hc'] at h; simp only [F_nil, List.append_nil] at h
    generalize q % 8 = r at h hr hr0
    interval_cases a <;> interval_cases r <;> first | omega | simp [cw] at h
  · rw [hc', F_cons] at h
    generalize F c'' = Z at h
    generalize q % 8 = r at h hr hr0
    interval_cases a <;> interval_cases r <;> first | omega | simp [cw] at h

end CentralStrQ.L103

open CentralStrQ CentralStrQ.L103 in
theorem solution (n m k : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (T : List ℕ) (hT : T.length = n) (hTb : ∀ c ∈ T, c < 2)
    (Pats : List (List ℕ)) (hPk : Pats.length = k)
    (hPm : ∀ P ∈ Pats, P.length = m ∧ ∀ c ∈ P, c < 2) (hPd : Pats.Nodup) :
    let C : ℕ → List ℕ := fun a => [0, 1, 1, 1, 0, a / 2, a % 2, 0]
    let CX : List ℕ → List ℕ := fun X => (X.map fun x => C (x + 1)).flatten
    let U : List ℕ := CX T ++ C 0 ++ (Pats.map fun P => CX P ++ C 3).flatten
    U.length = 8 * (n + 1 + k * (m + 1)) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ k →
        ((∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ x + m ≤ n + 1 ∧ factor T x (x + m) = Pats.getD (i - 1) []) ↔
          8 * m ≤ PLCP U (8 * (n + 1 + (i - 1) * (m + 1)) + 1)) := by
  intro C CX U
  set g : List ℕ → List ℕ := fun P => P.map (· + 1) ++ [3] with hg
  set Bc : List ℕ := (Pats.map g).flatten with hBc
  set T' : List ℕ := T.map (· + 1) with hT'
  set c : List ℕ := T' ++ 0 :: Bc with hc
  have hCX : ∀ X, CX X = F (X.map (· + 1)) := by
    intro X; simp [CX, C, F, cw, List.map_map, Function.comp_def]
  have hFB : ∀ L : List (List ℕ), F (L.map g).flatten = (L.map fun P => CX P ++ C 3).flatten := by
    intro L; induction L with
    | nil => rfl
    | cons P L ih => simp [g, ih, hCX]; rfl
  have hU : U = F c := by
    simp only [U, hc, F_append, F_cons, hBc, hFB, hCX]; simp [C, cw]; try rfl
  have hglen : ∀ P ∈ Pats, (g P).length = m + 1 := by
    intro P hP; simp [g, (hPm P hP).1]
  have hBlen : Bc.length = (m + 1) * k := by
    rw [hBc, length_flatten_uniform (m + 1) _ (by simpa using hglen), List.length_map, hPk]
  have hT'len : T'.length = n := by simp [hT', hT]
  have hclen : c.length = n + 1 + k * (m + 1) := by
    simp [hc, hT'len, hBlen]; ring
  have hUlen : U.length = 8 * (n + 1 + k * (m + 1)) := by rw [hU, F_length, hclen]
  refine ⟨hUlen, ?_⟩
  intro i hi1 hik
  have hi : i - 1 < Pats.length := by omega
  set P := Pats.getD (i - 1) [] with hPdef
  have hPget : Pats[i - 1] = P := by rw [hPdef, List.getD_eq_getElem _ _ hi]
  have hPmem : P ∈ Pats := hPget ▸ List.getElem_mem hi
  obtain ⟨hPlen, hPb⟩ := hPm P hPmem
  set P' := P.map (· + 1) with hP'
  have hP'len : P'.length = m := by simp [hP', hPlen]
  have h0P' : (0 : ℕ) ∉ P' := by simp [hP']
  have h3P' : (3 : ℕ) ∉ P' := by
    simp only [hP', List.mem_map, not_exists, not_and]; intro a ha h; have := hPb a ha; omega

  set R := ((Pats.drop i).map g).flatten with hR
  have hdropPats : Pats.drop (i - 1) = P :: Pats.drop i := by
    rw [List.drop_eq_getElem_cons hi, hPget]; congr 2; omega
  set ji := n + 1 + (i - 1) * (m + 1) with hji
  have hcji : c.drop ji = P' ++ 3 :: R := by
    rw [hc, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      show ji - T'.length = (i - 1) * (m + 1) + 1 by omega, List.drop_succ_cons, hBc,
      show (i - 1) * (m + 1) = (m + 1) * (i - 1) by ring,
      drop_flatten_uniform (m + 1) _ _ (by simpa using hglen), ← List.map_drop, hdropPats]
    simp [g, hP', hR]
  have hjilt : (i - 1) * (m + 1) + (m + 1) ≤ k * (m + 1) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hri : 8 * ji + 1 ∈ Finset.Icc 1 U.length := by
    rw [hUlen]; simp only [Finset.mem_Icc]; constructor <;> omega
  have hsuf : ∀ j, suffix U (8 * j + 1) = F (c.drop j) := by
    intro j; simp only [suffix, Nat.add_sub_cancel, hU, F_drop]
  have hSri : suffix U (8 * ji + 1) = F P' ++ cw 3 ++ F R := by
    rw [hsuf, hcji]; simp
  rw [PLCP_ge_iff U hri (by omega)]
  have hc4 : ∀ a ∈ c, a < 4 := by
    intro a ha
    simp only [hc, List.mem_append, List.mem_cons, hT', List.mem_map, hBc, List.mem_flatten] at ha
    rcases ha with ⟨t, ht, rfl⟩ | rfl | ⟨l, ⟨Q, hQ, rfl⟩, hl⟩
    · have := hTb t ht; omega
    · omega
    · simp only [g, List.mem_append, List.mem_map, List.mem_singleton] at hl
      rcases hl with ⟨t, ht, rfl⟩ | rfl
      · have := (hPm Q hQ).2 t ht; omega
      · omega
  constructor
  · 
    rintro ⟨x, hx1, hxn, hxm, hfac⟩
    have hTd : T.drop (x - 1) = P ++ T.drop (x - 1 + m) := by
      have : (T.drop (x - 1)).take m = P := by
        rw [← hfac, factor]; congr 1; omega
      rw [← this, ← List.drop_drop]; exact (List.take_append_drop _ _).symm
    have hcx : c.drop (x - 1) = P' ++ ((T.drop (x - 1 + m)).map (· + 1) ++ 0 :: Bc) := by
      rw [hc, List.drop_append_of_le_length (by omega), hT', ← List.map_drop, hTd]; simp [hP']
    have hsx : suffix U (8 * (x - 1) + 1) = F P' ++ F ((T.drop (x - 1 + m)).map (· + 1) ++ 0 :: Bc) := by
      rw [hsuf, hcx, F_append]
    refine ⟨8 * (x - 1) + 1, ?_, ?_, ?_⟩
    · rw [hUlen]; simp only [Finset.mem_Icc]; constructor <;> omega
    · rw [hsx, hSri, List.append_assoc]
      apply lt_append_left
      rcases hX : T.drop (x - 1 + m) with _ | ⟨t, X'⟩
      · simp [cw, List.cons_lt_cons_iff]
      · have ht : t < 2 := hTb t (List.mem_of_mem_drop (by rw [hX]; simp))
        simp only [List.map_cons, List.cons_append, F_cons, List.append_assoc]
        interval_cases t <;> simp [cw, List.cons_lt_cons_iff]
    · rw [LCE_def, hsx, hSri, List.append_assoc]
      have := lcp_append_self (F P') (F ((T.drop (x - 1 + m)).map (· + 1) ++ 0 :: Bc)) (cw 3 ++ F R)
      rwa [F_length, hP'len] at this
  · rintro ⟨p, hp, hlt, hl⟩
    rw [LCE_def, le_lcp_iff] at hl
    obtain ⟨hlp, -, htk⟩ := hl
    rw [hSri, List.append_assoc, List.take_left' (by rw [F_length, hP'len])] at htk
    have hq : suffix U p = (F c).drop (p - 1) := by simp [suffix, hU]
    obtain ⟨b, P'', hb⟩ : ∃ b P'', P' = b :: P'' := by
      rcases hh : P' with _ | ⟨b, P''⟩
      · rw [hh] at hP'len; simp at hP'len; omega
      · exact ⟨b, P'', rfl⟩
    have h5 : ((F c).drop (p - 1)).take 5 = [0, 1, 1, 1, 0] := by
      rw [← hq, show (5 : ℕ) = min 5 (8 * m) by omega, ← List.take_take, htk, hb, F_cons,
        List.take_append_of_le_length (by simp)]
      simp [cw]
    obtain ⟨hal, hjl⟩ := align c hc4 (p - 1) h5
    set j := (p - 1) / 8 with hjdef
    have hpj : p = 8 * j + 1 := by
      have := Nat.div_add_mod (p - 1) 8; simp only [Finset.mem_Icc] at hp; omega
    rw [hpj, hsuf, F_take] at htk
    have hct : (c.drop j).take m = P' := F_inj htk
    by_cases hjn : j < n
    · by_cases hfit : j + m ≤ n
      · refine ⟨j + 1, by omega, by omega, by omega, ?_⟩
        rw [hc, List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by simp [hT'len]; omega), hT', ← List.map_drop,
          ← List.map_take, hP'] at hct
        have := List.map_injective_iff.2 (add_left_injective 1) hct
        rw [factor, show j + 1 + m - (j + 1) = m by omega, show j + 1 - 1 = j by omega]
        exact this
      · exfalso; apply h0P'
        rw [← hct, hc, List.drop_append_of_le_length (by omega), List.take_append]
        have hl : (T'.drop j).length = n - j := by simp [hT'len]
        rw [List.take_of_length_le (by omega), hl, show m - (n - j) = (m - (n - j) - 1) + 1 by omega]
        simp
    · by_cases hjeq : j = n
      · exfalso; apply h0P'
        rw [← hct, hc, List.drop_append, List.drop_eq_nil_of_le (by omega), hT'len, hjeq,
          Nat.sub_self, show m = (m - 1) + 1 by omega]
        simp
      · have hcd : c.drop j = Bc.drop (j - (n + 1)) := by
          rw [hc, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hT'len,
            show j - n = (j - (n + 1)) + 1 by omega, List.drop_succ_cons]
        set j' := j - (n + 1) with hj'def
        set h := j' / (m + 1) with hhdef
        set s := j' % (m + 1) with hsdef
        have hj' : j' = (m + 1) * h + s := (Nat.div_add_mod j' (m + 1)).symm
        have hs : s < m + 1 := Nat.mod_lt _ (by omega)
        have hBd : Bc.drop j' = ((Pats.drop h).map g).flatten.drop s := by
          rw [hj', ← List.drop_drop, hBc, drop_flatten_uniform (m + 1) _ _ (by simpa using hglen),
            List.map_drop]
        rw [hcd, hBd] at hct
        by_cases hhk : h < Pats.length
        · rw [List.drop_eq_getElem_cons hhk] at hct
          have hQ := hPm _ (List.getElem_mem hhk)
          simp only [List.map_cons, List.flatten_cons, hg] at hct
          rw [List.drop_append_of_le_length (by simp [hQ.1]; omega),
            List.drop_append_of_le_length (by simp [hQ.1]; omega)] at hct
          by_cases hs0 : s = 0
          · rw [hs0, List.drop_zero, List.append_assoc,
              List.take_left' (by simp [hQ.1])] at hct
            have hQP : Pats[h] = P := List.map_injective_iff.2 (add_left_injective 1) hct
            rw [← hPget, hPd.getElem_inj_iff] at hQP
            exfalso
            have e : j' = (i - 1) * (m + 1) := by rw [hj', hs0, hQP]; ring
            have : p = 8 * ji + 1 := by rw [hpj]; omega
            rw [this] at hlt; exact lt_irrefl _ hlt
          · exfalso; apply h3P'
            rw [← hct, List.append_assoc, List.take_append,
              List.take_of_length_le (by simp [hQ.1]; try omega)]
            have hl : (List.drop s (List.map (fun x => x + 1) Pats[h])).length = m - s := by
              simp [hQ.1]
            rw [hl, show m - (m - s) = (m - (m - s) - 1) + 1 by omega]
            simp
        · rw [List.drop_eq_nil_of_le (as := Pats) (i := h) (by omega)] at hct
          have := congrArg List.length hct; simp at this; omega
