-- Prove2me | solution 1 for CentralStrQ.Supplement.lemma_6_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:40:20.2298+00:00
-- url     : https://prove2.me/submissions/78dd817f-33ad-47a6-9ba6-ef73a8573a3d

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_40.hex_51.Def_CentralStrQ_PLCPBitvector
import Definitions.hex_eb.hex_54.Def_ConstTimeISA_Main_Prefix
import Definitions.hex_28.hex_ac.Def_CentralStrQ_Supplement_TextArrays

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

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


set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CentralStrQ.Supplement.ExtmapMath

open CentralStrQ CentralStrQ.Supplement ConstTimeISA.Main

theorem app_lt_app_of_len : ∀ {U V : List ℕ} (X Y : List ℕ), U.length = V.length → U < V →
    U ++ X < V ++ Y
  | [], [], _, _, _, h => absurd h (lt_irrefl _)
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | a :: U, b :: V, X, Y, hl, h => by
    rcases List.cons_lt_cons_iff.1 h with h' | ⟨rfl, h'⟩
    · exact List.cons_lt_cons_iff.2 (Or.inl h')
    · exact List.cons_lt_cons_iff.2
        (Or.inr ⟨rfl, app_lt_app_of_len X Y (by simpa using hl) h'⟩)

theorem app_left_lt_iff : ∀ (U : List ℕ) {X Y : List ℕ}, U ++ X < U ++ Y ↔ X < Y
  | [], _, _ => Iff.rfl
  | a :: U, X, Y => by
    rw [List.cons_append, List.cons_append, List.cons_lt_cons_iff]
    simp only [lt_irrefl, false_or, true_and]
    exact app_left_lt_iff U

theorem lcp_app_same : ∀ (U X Y : List ℕ), lcp (U ++ X) (U ++ Y) = U.length + lcp X Y
  | [], X, Y => by simp
  | a :: U, X, Y => by
    rw [List.cons_append, List.cons_append, lcp_cons_cons, if_pos rfl, lcp_app_same U,
      List.length_cons]
    ring

theorem lcp_app_lt : ∀ {U V : List ℕ} (X Y : List ℕ), U.length = V.length → U ≠ V →
    lcp (U ++ X) (V ++ Y) < U.length
  | [], [], _, _, _, h => absurd rfl h
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | a :: U, b :: V, X, Y, hl, hne => by
    rw [List.cons_append, List.cons_append, lcp_cons_cons, List.length_cons]
    split_ifs with hab
    · subst hab
      have := lcp_app_lt X Y (by simpa using hl) (fun h' => hne (by rw [h']))
      omega
    · omega

theorem lt_rep (c : ℕ) (hc : 0 < c) : ∀ (k : ℕ) (U R S : List ℕ), U.length ≤ k →
    (∀ u ∈ U, u ≤ c) →
    U ++ 0 :: R < List.replicate (k + 1) c ++ S ∧
      lcp (U ++ 0 :: R) (List.replicate (k + 1) c ++ S) ≤ k
  | k, [], R, S, _, _ => by
    rw [List.nil_append, List.replicate_succ, List.cons_append, lcp_cons_cons]
    refine ⟨List.cons_lt_cons_iff.2 (Or.inl hc), ?_⟩
    rw [if_neg (by omega)]; omega
  | 0, u :: U, R, S, hl, _ => by simp at hl
  | k + 1, u :: U, R, S, hl, hu => by
    have hu' : u ≤ c := hu u (by simp)
    obtain ⟨h1, h2⟩ := lt_rep c hc k U R S (by simp at hl; omega)
      (fun x hx => hu x (by simp [hx]))
    rw [List.replicate_succ, List.cons_append, List.cons_append, lcp_cons_cons]
    rcases lt_or_eq_of_le hu' with h | rfl
    · exact ⟨List.cons_lt_cons_iff.2 (Or.inl h), by rw [if_neg (by omega)]; omega⟩
    · exact ⟨List.cons_lt_cons_iff.2 (Or.inr ⟨rfl, h1⟩), by rw [if_pos rfl]; omega⟩

theorem lt_app_zero : ∀ {X Y : List ℕ}, X < Y → X ++ [0] < Y ++ [0]
  | [], [], h => absurd h (lt_irrefl _)
  | _ :: _, [], h => absurd h (List.not_lt_nil _)
  | [], b :: Y, _ => by
    rw [List.nil_append, List.cons_append]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact List.cons_lt_cons_iff.2 (Or.inr ⟨rfl, by
        cases Y <;> simp [List.nil_lt_cons]⟩)
    · exact List.cons_lt_cons_iff.2 (Or.inl hb)
  | a :: X, b :: Y, h => by
    rw [List.cons_append, List.cons_append]
    rcases List.cons_lt_cons_iff.1 h with h' | ⟨rfl, h'⟩
    · exact List.cons_lt_cons_iff.2 (Or.inl h')
    · exact List.cons_lt_cons_iff.2 (Or.inr ⟨rfl, lt_app_zero h'⟩)

theorem lt_app_zero_iff {X Y : List ℕ} : X ++ [0] < Y ++ [0] ↔ X < Y := by
  refine ⟨fun h => ?_, lt_app_zero⟩
  rcases lt_trichotomy X Y with h' | rfl | h'
  · exact h'
  · exact absurd h (lt_irrefl _)
  · exact absurd (lt_trans h (lt_app_zero h')) (lt_irrefl _)

theorem zero_lt_app_zero : ∀ {X : List ℕ}, X ≠ [] → [0] < X ++ [0]
  | [], h => absurd rfl h
  | a :: X, _ => by
    rw [List.cons_append]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact List.cons_lt_cons_iff.2 (Or.inr ⟨rfl, by cases X <;> simp [List.nil_lt_cons]⟩)
    · exact List.cons_lt_cons_iff.2 (Or.inl ha)

def dig (b k x : ℕ) : List ℕ := (List.range k).map fun i => x / b ^ (k - 1 - i) % b

theorem dig_length (b k x : ℕ) : (dig b k x).length = k := by simp [dig]

theorem dig_succ (b k x : ℕ) : dig b (k + 1) x = dig b k (x / b) ++ [x % b] := by
  unfold dig
  rw [List.range_succ, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
    congr 3; omega
  · simp

theorem dig_lt_of_mem (b k x : ℕ) (hb : 0 < b) : ∀ u ∈ dig b k x, u < b := by
  intro u hu
  simp only [dig, List.mem_map] at hu
  obtain ⟨i, _, rfl⟩ := hu
  exact Nat.mod_lt _ hb

theorem dig_lt (b : ℕ) (hb : 0 < b) : ∀ (k x y : ℕ), x < y → y < b ^ k → dig b k x < dig b k y
  | 0, x, y, hxy, hy => by simp at hy; omega
  | k + 1, x, y, hxy, hy => by
    rw [dig_succ, dig_succ]
    have hxb : x / b ≤ y / b := Nat.div_le_div_right hxy.le
    have hyb : y / b < b ^ k := by
      rw [Nat.div_lt_iff_lt_mul hb]; rw [pow_succ] at hy; exact hy
    rcases lt_or_eq_of_le hxb with h | h
    · exact app_lt_app_of_len _ _ (by simp [dig_length]) (dig_lt b hb k _ _ h hyb)
    · rw [h, app_left_lt_iff]
      have h1 := Nat.div_add_mod x b
      have h2 := Nat.div_add_mod y b
      rw [h] at h1
      exact List.cons_lt_cons_iff.2 (Or.inl (by omega))

section Blocks
variable (σ₁ σ₂ : ℕ)

theorem mapSym_eq (x : ℕ) : mapSym σ₁ σ₂ x = dig σ₂ (Nat.clog σ₂ σ₁) x := rfl

theorem extmapSym_eq (x : ℕ) : extmapSym σ₁ σ₂ x =
    List.replicate (Nat.clog σ₂ σ₁ + 1) (σ₂ - 1) ++ 0 :: (dig σ₂ (Nat.clog σ₂ σ₁) x ++ [0]) := by
  simp [extmapSym, mapSym_eq]

theorem extmapSym_length (x : ℕ) : (extmapSym σ₁ σ₂ x).length = 2 * Nat.clog σ₂ σ₁ + 3 := by
  rw [extmapSym_eq]; simp [dig_length]; ring

theorem extmapSym_lt (h2 : 2 ≤ σ₂) {x y : ℕ} (hxy : x < y) (hy : y < σ₁) :
    extmapSym σ₁ σ₂ x < extmapSym σ₁ σ₂ y := by
  rw [extmapSym_eq, extmapSym_eq, app_left_lt_iff]
  refine List.cons_lt_cons_iff.2 (Or.inr ⟨rfl, ?_⟩)
  refine app_lt_app_of_len _ _ (by simp [dig_length]) (dig_lt σ₂ (by omega) _ _ _ hxy ?_)
  exact lt_of_lt_of_le hy (Nat.le_pow_clog (by omega) _)

theorem extmapSym_isStr (h2 : 2 ≤ σ₂) (x : ℕ) : IsStr σ₂ (extmapSym σ₁ σ₂ x) := by
  intro u hu
  rw [extmapSym_eq] at hu
  simp only [List.mem_append, List.mem_replicate, List.mem_cons,
    List.not_mem_nil, or_false] at hu
  rcases hu with ⟨_, rfl⟩ | rfl | hu | rfl
  · omega
  · omega
  · exact dig_lt_of_mem _ _ _ (by omega) u hu
  · omega

theorem extmap_cons (x : ℕ) (S : List ℕ) :
    extmap σ₁ σ₂ (x :: S) = extmapSym σ₁ σ₂ x ++ extmap σ₁ σ₂ S := by
  simp [extmap]

@[simp] theorem extmap_nil : extmap σ₁ σ₂ [] = [] := by simp [extmap]

theorem extmap_length (S : List ℕ) :
    (extmap σ₁ σ₂ S).length = (2 * Nat.clog σ₂ σ₁ + 3) * S.length := by
  induction S with
  | nil => simp
  | cons x S ih => rw [extmap_cons, List.length_append, extmapSym_length, ih]; simp; ring

theorem extmap_isStr (h2 : 2 ≤ σ₂) (S : List ℕ) : IsStr σ₂ (extmap σ₁ σ₂ S) := by
  intro u hu
  simp only [extmap, List.mem_flatMap] at hu
  obtain ⟨x, _, hx⟩ := hu
  exact extmapSym_isStr σ₁ σ₂ h2 x u hx

theorem extmap_lt (h2 : 2 ≤ σ₂) : ∀ (A B : List ℕ), IsStr σ₁ A → IsStr σ₁ B → A < B →
    extmap σ₁ σ₂ A < extmap σ₁ σ₂ B
  | [], [], _, _, h => absurd h (lt_irrefl _)
  | _ :: _, [], _, _, h => absurd h (List.not_lt_nil _)
  | [], b :: B, _, _, _ => by
    rw [extmap_nil, extmap_cons]
    have : extmapSym σ₁ σ₂ b ≠ [] := by
      intro h; have := extmapSym_length σ₁ σ₂ b; rw [h] at this; simp at this
    obtain ⟨u, U, hu⟩ := List.exists_cons_of_ne_nil this
    rw [hu, List.cons_append]; exact List.nil_lt_cons _ _
  | a :: A, b :: B, hA, hB, h => by
    rw [extmap_cons, extmap_cons]
    rcases List.cons_lt_cons_iff.1 h with h' | ⟨rfl, h'⟩
    · exact app_lt_app_of_len _ _ (by simp [extmapSym_length])
        (extmapSym_lt σ₁ σ₂ h2 h' (hB b (by simp)))
    · rw [app_left_lt_iff]
      exact extmap_lt h2 A B (fun u hu => hA u (by simp [hu])) (fun u hu => hB u (by simp [hu])) h'

theorem extmap_lt_iff (h2 : 2 ≤ σ₂) {A B : List ℕ} (hA : IsStr σ₁ A) (hB : IsStr σ₁ B) :
    extmap σ₁ σ₂ A < extmap σ₁ σ₂ B ↔ A < B := by
  refine ⟨fun h => ?_, extmap_lt σ₁ σ₂ h2 A B hA hB⟩
  rcases lt_trichotomy A B with h' | rfl | h'
  · exact h'
  · exact absurd h (lt_irrefl _)
  · exact absurd (lt_trans h (extmap_lt σ₁ σ₂ h2 B A hB hA h')) (lt_irrefl _)

theorem extmapSym_inj (h2 : 2 ≤ σ₂) {x y : ℕ} (hx : x < σ₁) (hy : y < σ₁) (hne : x ≠ y) :
    extmapSym σ₁ σ₂ x ≠ extmapSym σ₁ σ₂ y := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact ne_of_lt (extmapSym_lt σ₁ σ₂ h2 h hy)
  · exact ne_of_gt (extmapSym_lt σ₁ σ₂ h2 h hx)

theorem lcp_extmap (h2 : 2 ≤ σ₂) : ∀ (A B : List ℕ), IsStr σ₁ A → IsStr σ₁ B →
    lcp (extmap σ₁ σ₂ A) (extmap σ₁ σ₂ B) / (2 * Nat.clog σ₂ σ₁ + 3) = lcp A B
  | [], B, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | a :: A, b :: B, hA, hB => by
    rw [extmap_cons, extmap_cons, lcp_cons_cons]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, lcp_app_same, extmapSym_length,
        ← lcp_extmap h2 A B (fun u hu => hA u (by simp [hu])) (fun u hu => hB u (by simp [hu]))]
      rw [Nat.add_div_left _ (by omega)]
    · rw [if_neg hab]
      have := lcp_app_lt (extmap σ₁ σ₂ A) (extmap σ₁ σ₂ B) (by simp [extmapSym_length])
        (extmapSym_inj σ₁ σ₂ h2 (hA a (by simp)) (hB b (by simp)) hab)
      rw [extmapSym_length] at this
      exact Nat.div_eq_of_lt this

end Blocks

section Shift

theorem ISA_shift {T T' : List ℕ} (g : ℕ → ℕ) (D : ℕ)
    (hg : ∀ p ∈ Finset.Icc 1 T.length, g p ∈ Finset.Icc 1 T'.length)
    (hinj : ∀ p ∈ Finset.Icc 1 T.length, ∀ p' ∈ Finset.Icc 1 T.length, g p = g p' → p = p')
    (hord : ∀ p ∈ Finset.Icc 1 T.length, ∀ p' ∈ Finset.Icc 1 T.length,
      suffix T' (g p') < suffix T' (g p) ↔ suffix T p' < suffix T p)
    (hout : ∀ j ∈ Finset.Icc 1 T'.length, (∀ p ∈ Finset.Icc 1 T.length, g p ≠ j) →
      ∀ p ∈ Finset.Icc 1 T.length, suffix T' j < suffix T' (g p))
    (hlen : T'.length = D + T.length) :
    ∀ p ∈ Finset.Icc 1 T.length, ISA T' (g p) = D + ISA T p := by
  intro p hp
  rw [ISA_eq, ISA_eq]
  set I := Finset.Icc 1 T.length
  set I' := Finset.Icc 1 T'.length
  set G := I.image g
  have hGI : G ⊆ I' := by
    intro x hx; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx; exact hg q hq
  have hGcard : G.card = T.length := by
    rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h)]; simp [I]
  have hsplit : I' = G ∪ (I' \ G) := (Finset.union_sdiff_of_subset hGI).symm
  set P : ℕ → Prop := fun j => suffix T' j < suffix T' (g p)
  have h1 : (I'.filter P) = (G.filter P) ∪ ((I' \ G).filter P) := by
    rw [← Finset.filter_union, ← hsplit]
  have h2 : (I' \ G).filter P = I' \ G := by
    rw [Finset.filter_eq_self]
    intro j hj
    rw [Finset.mem_sdiff] at hj
    exact hout j hj.1 (fun q hq hqj => hj.2 (Finset.mem_image.2 ⟨q, hq, hqj⟩)) p hp
  have h3 : G.filter P = (I.filter fun p' => suffix T p' < suffix T p).image g := by
    rw [Finset.filter_image]
    congr 1
    apply Finset.filter_congr
    intro q hq; exact hord p hp q hq
  have h4 : ((I.filter fun p' => suffix T p' < suffix T p).image g).card =
      (I.filter fun p' => suffix T p' < suffix T p).card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb h
    exact hinj a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 h
  have h5 : (I' \ G).card = D := by
    rw [Finset.card_sdiff_of_subset hGI, hGcard]; simp [I', hlen]
  have hdisj : Disjoint (G.filter P) ((I' \ G).filter P) :=
    Finset.disjoint_filter_filter Finset.disjoint_sdiff
  show 1 + (I'.filter P).card = D + (1 + _)
  rw [h1, Finset.card_union_of_disjoint hdisj, h2, h3, h4, h5]
  omega

theorem SA_shift {T T' : List ℕ} (g : ℕ → ℕ) (D : ℕ)
    (hg : ∀ p ∈ Finset.Icc 1 T.length, g p ∈ Finset.Icc 1 T'.length)
    (hshift : ∀ p ∈ Finset.Icc 1 T.length, ISA T' (g p) = D + ISA T p)
    {r : ℕ} (hr : r ∈ Finset.Icc 1 T.length) : SA T' (D + r) = g (SA T r) := by
  have := hshift _ (SA_mem T hr)
  rw [ISA_SA T hr] at this
  rw [← this, SA_ISA T' (hg _ (SA_mem T hr))]

theorem ISA_out_le {T T' : List ℕ} (g : ℕ → ℕ) (D : ℕ)
    (hlen : T'.length = D + T.length)
    (hshift : ∀ p ∈ Finset.Icc 1 T.length, ISA T' (g p) = D + ISA T p)
    (hg : ∀ p ∈ Finset.Icc 1 T.length, g p ∈ Finset.Icc 1 T'.length)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 T'.length) (hout : ∀ p ∈ Finset.Icc 1 T.length, g p ≠ j) :
    ISA T' j ≤ D := by
  by_contra hc
  have hle := ISA_le T' hj
  have hr : ISA T' j - D ∈ Finset.Icc 1 T.length := by
    simp only [Finset.mem_Icc] at hle ⊢; omega
  have h1 := hshift _ (SA_mem T hr)
  rw [ISA_SA T hr, show D + (ISA T' j - D) = ISA T' j by omega] at h1
  exact hout _ (SA_mem T hr) (ISA_inj T' (hg _ (SA_mem T hr)) hj h1)

theorem ISA_last_of_zero {T : List ℕ} {X : List ℕ} (hX : T = X ++ [0]) :
    ISA T T.length = 1 := by
  rw [ISA_eq_one_iff]
  intro p hp hlt
  have hs : suffix T T.length = [0] := by
    subst hX; simp [suffix]
  rw [hs] at hlt
  simp only [Finset.mem_Icc] at hp
  rw [suffix_cons T hp.1 hp.2] at hlt
  rcases List.cons_lt_cons_iff.1 hlt with h | ⟨_, h⟩
  · exact Nat.not_lt_zero _ h
  · exact List.not_lt_nil _ h

theorem SA_one_of_zero {T : List ℕ} {X : List ℕ} (hX : T = X ++ [0]) :
    SA T 1 = T.length := by
  have hm : T.length ∈ Finset.Icc 1 T.length := by subst hX; simp
  rw [← ISA_last_of_zero hX, SA_ISA T hm]

theorem LF_ISA (T : List ℕ) {x : ℕ} (hx : x ∈ Finset.Icc 1 T.length) :
    LF T (ISA T x) = ISA T (if 1 < x then x - 1 else T.length) := by
  unfold LF; rw [SA_ISA T hx]; split_ifs <;> rfl

theorem LFinv_ISA (T : List ℕ) {x : ℕ} (hx : x ∈ Finset.Icc 1 T.length) :
    LFinv T (ISA T x) = ISA T (if x < T.length then x + 1 else 1) := by
  unfold LFinv; rw [SA_ISA T hx]; split_ifs <;> rfl

theorem LF_iter (T : List ℕ) {x : ℕ} (hx : x ∈ Finset.Icc 1 T.length) :
    ∀ h : ℕ, h < x → (LF T)^[h] (ISA T x) = ISA T (x - h)
  | 0, _ => rfl
  | h + 1, hh => by
    rw [Function.iterate_succ_apply', LF_iter T hx h (by omega),
      LF_ISA T (by simp only [Finset.mem_Icc] at hx ⊢; omega), if_pos (by omega)]
    congr 1

theorem LFinv_iter (T : List ℕ) {x : ℕ} (hx : x ∈ Finset.Icc 1 T.length) :
    ∀ h : ℕ, x + h ≤ T.length → (LFinv T)^[h] (ISA T x) = ISA T (x + h)
  | 0, _ => rfl
  | h + 1, hh => by
    rw [Function.iterate_succ_apply', LFinv_iter T hx h (by omega),
      LFinv_ISA T (by simp only [Finset.mem_Icc] at hx ⊢; omega), if_pos (by omega)]
    congr 1

end Shift

section Suffixes
variable (σ₁ σ₂ : ℕ)

theorem drop_extmap : ∀ (m : ℕ) (S : List ℕ),
    (extmap σ₁ σ₂ S).drop (m * (2 * Nat.clog σ₂ σ₁ + 3)) = extmap σ₁ σ₂ (S.drop m)
  | 0, S => by simp
  | m + 1, [] => by simp
  | m + 1, x :: S => by
    rw [extmap_cons, List.drop_succ_cons, ← drop_extmap m S,
      show (m + 1) * (2 * Nat.clog σ₂ σ₁ + 3) =
        (extmapSym σ₁ σ₂ x).length + m * (2 * Nat.clog σ₂ σ₁ + 3) by
          rw [extmapSym_length]; ring,
      List.drop_append]
    simp

theorem suffix_block (S : List ℕ) {p : ℕ} (hp : 1 ≤ p) :
    suffix (extmap σ₁ σ₂ S) ((p - 1) * (2 * Nat.clog σ₂ σ₁ + 3) + 1) =
      extmap σ₁ σ₂ (suffix S p) := by
  unfold suffix; rw [Nat.add_sub_cancel, drop_extmap]

theorem extmapSym_drop (h2 : 2 ≤ σ₂) (x : ℕ) {t : ℕ} (ht1 : 1 ≤ t)
    (ht2 : t ≤ 2 * Nat.clog σ₂ σ₁ + 2) :
    ∃ U R, (extmapSym σ₁ σ₂ x).drop t = U ++ 0 :: R ∧ U.length ≤ Nat.clog σ₂ σ₁ ∧
      ∀ u ∈ U, u ≤ σ₂ - 1 := by
  rw [extmapSym_eq]
  by_cases htk : t ≤ Nat.clog σ₂ σ₁ + 1
  · refine ⟨List.replicate (Nat.clog σ₂ σ₁ + 1 - t) (σ₂ - 1), dig σ₂ (Nat.clog σ₂ σ₁) x ++ [0],
      ?_, by simp; omega, by simp [List.mem_replicate]⟩
    rw [List.drop_append_of_le_length (by simp; omega), List.drop_replicate]
  · refine ⟨(dig σ₂ (Nat.clog σ₂ σ₁) x).drop (t - (Nat.clog σ₂ σ₁ + 2)), [], ?_, ?_, ?_⟩
    · rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega),
        List.nil_append, List.length_replicate,
        show t - (Nat.clog σ₂ σ₁ + 1) = (t - (Nat.clog σ₂ σ₁ + 2)) + 1 by omega,
        List.drop_succ_cons, List.drop_append_of_le_length (by simp [dig_length]; omega)]
    · simp [dig_length]
    · intro u hu
      have := dig_lt_of_mem σ₂ _ x (by omega) u (List.mem_of_mem_drop hu)
      omega

theorem suffix_nonblock (h2 : 2 ≤ σ₂) (S : List ℕ) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 (extmap σ₁ σ₂ S).length)
    (hnb : (j - 1) % (2 * Nat.clog σ₂ σ₁ + 3) ≠ 0) :
    ∃ U R, suffix (extmap σ₁ σ₂ S) j = U ++ 0 :: R ∧ U.length ≤ Nat.clog σ₂ σ₁ ∧
      ∀ u ∈ U, u ≤ σ₂ - 1 := by
  rw [extmap_length, Finset.mem_Icc] at hj
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 2 * Nat.clog σ₂ σ₁ + 3 := ⟨_, rfl⟩
  rw [← hδ] at hj hnb
  obtain ⟨q, t, hjq, htδ⟩ : ∃ q t, j - 1 = q * δ + t ∧ t < δ :=
    ⟨(j - 1) / δ, (j - 1) % δ, by rw [mul_comm]; exact (Nat.div_add_mod _ _).symm,
      Nat.mod_lt _ (by omega)⟩
  have ht : (j - 1) % δ = t := by
    rw [hjq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htδ]
  have hq : q < S.length := by
    by_contra hc
    have : S.length * δ ≤ q * δ := Nat.mul_le_mul_right _ (by omega)
    rw [mul_comm] at this; omega
  obtain ⟨U, R, hUR, hU, hu⟩ :=
    extmapSym_drop σ₁ σ₂ h2 (S[q]'hq) (t := t) (by omega) (by omega)
  subst hδ
  refine ⟨U, R ++ extmap σ₁ σ₂ (S.drop (q + 1)), ?_, hU, hu⟩
  unfold suffix
  rw [hjq, ← List.drop_drop, drop_extmap, List.drop_eq_getElem_cons hq, extmap_cons,
    List.drop_append_of_le_length (by rw [extmapSym_length]; omega), hUR]
  simp

end Suffixes

section Setup
variable {σ₁ σ₂ δ : ℕ}

theorem block_mem (hδ : δ = 2 * Nat.clog σ₂ σ₁ + 3) {S : List ℕ} {p : ℕ}
    (hp : p ∈ Finset.Icc 1 S.length) :
    (p - 1) * δ + 1 ∈ Finset.Icc 1 (extmap σ₁ σ₂ S).length := by
  rw [extmap_length, ← hδ]
  simp only [Finset.mem_Icc] at hp ⊢
  have := Nat.mul_le_mul_right δ (show p - 1 + 1 ≤ S.length by omega)
  rw [add_mul, one_mul, mul_comm S.length] at this
  omega

theorem block_inj (hδ : δ = 2 * Nat.clog σ₂ σ₁ + 3) {p p' : ℕ} (hp : 1 ≤ p) (hp' : 1 ≤ p')
    (h : (p - 1) * δ + 1 = (p' - 1) * δ + 1) : p = p' := by
  have := Nat.eq_of_mul_eq_mul_right (show 0 < δ by omega) (by omega : (p - 1) * δ = (p' - 1) * δ)
  omega

theorem block_of_mod (hδ : δ = 2 * Nat.clog σ₂ σ₁ + 3) {S : List ℕ} {j : ℕ}
    (hj : j ∈ Finset.Icc 1 (extmap σ₁ σ₂ S).length) (h0 : (j - 1) % δ = 0) :
    ∃ p ∈ Finset.Icc 1 S.length, (p - 1) * δ + 1 = j := by
  rw [extmap_length, ← hδ, Finset.mem_Icc] at hj
  refine ⟨(j - 1) / δ + 1, Finset.mem_Icc.2 ⟨Nat.le_add_left 1 _, ?_⟩, ?_⟩
  · have : (j - 1) / δ < S.length := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [mul_comm] at hj; omega
    omega
  · rw [Nat.add_sub_cancel, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h0)]; omega

theorem block_mod (hδ : δ = 2 * Nat.clog σ₂ σ₁ + 3) (p : ℕ) : ((p - 1) * δ + 1 - 1) % δ = 0 := by
  rw [Nat.add_sub_cancel, Nat.mul_mod_left]

theorem isStr_suffix {S : List ℕ} (hS : IsStr σ₁ S) (p : ℕ) : IsStr σ₁ (suffix S p) :=
  fun u hu => hS u (List.mem_of_mem_drop hu)

theorem ISA_block (h2 : 2 ≤ σ₂) (hδ : δ = 2 * Nat.clog σ₂ σ₁ + 3) {S : List ℕ}
    (hS : IsStr σ₁ S) :
    ∀ p ∈ Finset.Icc 1 S.length,
      ISA (extmap σ₁ σ₂ S) ((p - 1) * δ + 1) = (δ - 1) * S.length + ISA S p := by
  refine ISA_shift (fun p => (p - 1) * δ + 1) _ (fun p hp => block_mem hδ hp)
    (fun p hp p' hp' h => block_inj hδ (Finset.mem_Icc.1 hp).1 (Finset.mem_Icc.1 hp').1 h)
    ?_ ?_ ?_
  · intro p hp p' hp'
    rw [hδ, suffix_block σ₁ σ₂ S (Finset.mem_Icc.1 hp).1,
      suffix_block σ₁ σ₂ S (Finset.mem_Icc.1 hp').1,
      extmap_lt_iff σ₁ σ₂ h2 (isStr_suffix hS _) (isStr_suffix hS _)]
  · intro j hj hnot p hp
    have hnb : (j - 1) % δ ≠ 0 := by
      intro h0
      obtain ⟨q, hq, hqj⟩ := block_of_mod hδ hj h0
      exact hnot q hq hqj
    rw [hδ] at hnb
    obtain ⟨U, R, hUR, hU, hu⟩ := suffix_nonblock σ₁ σ₂ h2 S hj hnb
    rw [hUR, hδ, suffix_block σ₁ σ₂ S (Finset.mem_Icc.1 hp).1,
      suffix_cons S (Finset.mem_Icc.1 hp).1 (Finset.mem_Icc.1 hp).2, extmap_cons, extmapSym_eq,
      List.append_assoc]
    exact (lt_rep (σ₂ - 1) (by omega) _ U R _ hU hu).1
  · rw [extmap_length, ← hδ]
    have : δ = (δ - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring

theorem SA_block (h2 : 2 ≤ σ₂) (hδ : δ = 2 * Nat.clog σ₂ σ₁ + 3) {S : List ℕ}
    (hS : IsStr σ₁ S) {r : ℕ} (hr : r ∈ Finset.Icc 1 S.length) :
    SA (extmap σ₁ σ₂ S) ((δ - 1) * S.length + r) = (SA S r - 1) * δ + 1 :=
  SA_shift (fun p => (p - 1) * δ + 1) _ (fun p hp => block_mem hδ hp) (ISA_block h2 hδ hS) hr

theorem extmap_len' (hδ : δ = 2 * Nat.clog σ₂ σ₁ + 3) (S : List ℕ) :
    (extmap σ₁ σ₂ S).length = (δ - 1) * S.length + S.length := by
  rw [extmap_length, ← hδ]
  have : δ = (δ - 1) + 1 := by omega
  conv_lhs => rw [this]
  ring

theorem ISA_nonblock_le (h2 : 2 ≤ σ₂) (hδ : δ = 2 * Nat.clog σ₂ σ₁ + 3) {S : List ℕ}
    (hS : IsStr σ₁ S) {j : ℕ} (hj : j ∈ Finset.Icc 1 (extmap σ₁ σ₂ S).length)
    (hnb : (j - 1) % δ ≠ 0) : ISA (extmap σ₁ σ₂ S) j ≤ (δ - 1) * S.length := by
  refine ISA_out_le (fun p => (p - 1) * δ + 1) _ (extmap_len' hδ S) (ISA_block h2 hδ hS)
    (fun p hp => block_mem hδ hp) hj ?_
  intro p _ hpj
  apply hnb; rw [← hpj]; exact block_mod hδ p

theorem SA_low (h2 : 2 ≤ σ₂) (hδ : δ = 2 * Nat.clog σ₂ σ₁ + 3) {S : List ℕ}
    (hS : IsStr σ₁ S) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ (δ - 1) * S.length) :
    SA (extmap σ₁ σ₂ S) i ∈ Finset.Icc 1 (extmap σ₁ σ₂ S).length ∧
      (SA (extmap σ₁ σ₂ S) i - 1) % δ ≠ 0 := by
  have hiI : i ∈ Finset.Icc 1 (extmap σ₁ σ₂ S).length := by
    rw [extmap_len' hδ]; simp only [Finset.mem_Icc]; omega
  refine ⟨SA_mem _ hiI, fun h0 => ?_⟩
  obtain ⟨p, hp, hpj⟩ := block_of_mod hδ (SA_mem _ hiI) h0
  have := ISA_block h2 hδ hS p hp
  rw [hpj, ISA_SA _ hiI] at this
  have := one_le_ISA S p
  omega

theorem extmap_ends (σ₁ σ₂ : ℕ) {S : List ℕ} (hS : S ≠ []) :
    ∃ X, extmap σ₁ σ₂ S = X ++ [0] := by
  rw [← List.dropLast_append_getLast hS]
  refine ⟨extmap σ₁ σ₂ S.dropLast ++ (List.replicate (Nat.clog σ₂ σ₁ + 1) (σ₂ - 1) ++
    0 :: dig σ₂ (Nat.clog σ₂ σ₁) (S.getLast hS)), ?_⟩
  simp [extmap, extmapSym_eq]

end Setup

section AppZero

theorem suffix_app0 (T : List ℕ) {p : ℕ} (hp : p ≤ T.length + 1) :
    suffix (T ++ [0]) p = suffix T p ++ [0] := by
  unfold suffix; rw [List.drop_append_of_le_length (by omega)]

theorem ISA_app0 (T : List ℕ) :
    ∀ p ∈ Finset.Icc 1 T.length, ISA (T ++ [0]) p = 1 + ISA T p := by
  refine ISA_shift (fun p => p) 1 ?_ (fun p _ p' _ h => h) ?_ ?_ (by simp; omega)
  · intro p hp; simp only [Finset.mem_Icc, List.length_append, List.length_singleton] at hp ⊢
    omega
  · intro p hp p' hp'
    simp only [Finset.mem_Icc] at hp hp'
    rw [suffix_app0 T (by omega), suffix_app0 T (by omega), lt_app_zero_iff]
  · intro j hj hnot p hp
    simp only [Finset.mem_Icc, List.length_append, List.length_singleton] at hj hp
    have hjn : j = T.length + 1 := by
      by_contra hc; exact hnot j (Finset.mem_Icc.2 ⟨hj.1, by omega⟩) rfl
    rw [suffix_app0 T (by omega), suffix_app0 T (by omega), hjn,
      suffix_eq_nil T (by omega), List.nil_append]
    exact zero_lt_app_zero (suffix_ne_nil T hp.1 hp.2)

theorem SA_app0 (T : List ℕ) {r : ℕ} (hr : r ∈ Finset.Icc 1 T.length) :
    SA (T ++ [0]) (1 + r) = SA T r :=
  SA_shift (fun p => p) 1 (fun p hp => by
    simp only [Finset.mem_Icc, List.length_append, List.length_singleton] at hp ⊢; omega)
    (ISA_app0 T) hr

theorem SA_app0_one (T : List ℕ) : SA (T ++ [0]) 1 = T.length + 1 := by
  rw [SA_one_of_zero (T := T ++ [0]) rfl]; simp

theorem ISA_app0_last (T : List ℕ) : ISA (T ++ [0]) (T.length + 1) = 1 := by
  have := ISA_last_of_zero (T := T ++ [0]) rfl
  simpa using this

end AppZero

section Identities
variable (σ₁ σ₂ : ℕ)

theorem cast_block (P δ k : ℕ) (hP : 1 ≤ P) (hδ : δ = 2 * k + 3) :
    (P : ℚ) = ((((P - 1) * δ + 1 : ℕ) : ℚ) - 1) / (2 * k + 3) + 1 := by
  subst hδ
  push_cast [Nat.cast_sub hP]
  field_simp
  ring

theorem block_mod_one {δ : ℕ} (hδ : 2 ≤ δ) (P : ℕ) : ((P - 1) * δ + 1) % δ = 1 := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

theorem not_mod_one {δ q : ℕ} (hq : 1 ≤ q) (h : (q - 1) % δ ≠ 0) : q % δ ≠ 1 := by
  intro h1; apply h
  have := Nat.div_add_mod q δ
  rw [show q - 1 = δ * (q / δ) by omega, Nat.mul_mod_right]

theorem one_le_Delta {δ n : ℕ} (hδ : 2 ≤ δ) (hn : 1 ≤ n) : 1 ≤ (δ - 1) * n := by
  have := Nat.mul_le_mul (show 1 ≤ δ - 1 by omega) hn; simpa using this

theorem phi_nat (h2 : 2 ≤ σ₂) {δ : ℕ} (hδ : δ = 2 * Nat.clog σ₂ σ₁ + 3) {T : List ℕ}
    (hT : IsStr σ₁ T) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length) :
    (ISA T j ≠ 1 → Phi (extmap σ₁ σ₂ T) ((j - 1) * δ + 1) = (Phi T j - 1) * δ + 1 ∧
        1 ≤ Phi T j) ∧
    (ISA T j = 1 → (Phi (extmap σ₁ σ₂ T) ((j - 1) * δ + 1) - 1) % δ ≠ 0 ∧
      1 ≤ Phi (extmap σ₁ σ₂ T) ((j - 1) * δ + 1) ∧
      Phi (extmap σ₁ σ₂ T) (extmap σ₁ σ₂ T).length = (Phi T j - 1) * δ + 1 ∧ 1 ≤ Phi T j) := by
  have hn : 1 ≤ T.length := (Finset.mem_Icc.1 hj).1.trans (Finset.mem_Icc.1 hj).2
  have hlen := extmap_len' hδ T
  have hΔ : 1 ≤ (δ - 1) * T.length := one_le_Delta (by omega) hn
  have hr := ISA_mem T hj
  obtain ⟨hra, hrb⟩ := Finset.mem_Icc.1 hr
  have hI := ISA_block h2 hδ hT j hj
  have h1I : 1 ∈ Finset.Icc 1 (extmap σ₁ σ₂ T).length := by
    simp only [Finset.mem_Icc]; omega
  have hne : (j - 1) * δ + 1 ≠ SA (extmap σ₁ σ₂ T) 1 := by
    intro h; have := ISA_SA _ h1I; rw [← h, hI] at this; omega
  have hPhi2 : Phi (extmap σ₁ σ₂ T) ((j - 1) * δ + 1) =
      SA (extmap σ₁ σ₂ T) ((δ - 1) * T.length + ISA T j - 1) := by
    unfold Phi; rw [if_neg hne, hI]
  have hn1 : T.length ∈ Finset.Icc 1 T.length := Finset.mem_Icc.2 ⟨hn, le_rfl⟩
  refine ⟨fun hr1 => ?_, fun hr1 => ?_⟩
  · have hjs : j ≠ SA T 1 := by
      intro h; apply hr1; rw [h, ISA_SA T (Finset.mem_Icc.2 ⟨le_rfl, hn⟩)]
    have hr' : ISA T j - 1 ∈ Finset.Icc 1 T.length := by
      simp only [Finset.mem_Icc] at hr ⊢; omega
    have hPhi : Phi T j = SA T (ISA T j - 1) := by unfold Phi; rw [if_neg hjs]
    rw [hPhi2, hPhi, show (δ - 1) * T.length + ISA T j - 1 = (δ - 1) * T.length + (ISA T j - 1)
      by omega, SA_block h2 hδ hT hr']
    exact ⟨rfl, (Finset.mem_Icc.1 (SA_mem T hr')).1⟩
  · have hjs : j = SA T 1 := by rw [← hr1, SA_ISA T hj]
    have hPhi : Phi T j = SA T T.length := by unfold Phi; rw [if_pos hjs]
    obtain ⟨hlow, hnb⟩ := SA_low h2 hδ hT (i := (δ - 1) * T.length) hΔ le_rfl
    obtain ⟨X, hX⟩ := extmap_ends σ₁ σ₂ (S := T) (by rintro rfl; simp at hn)
    have hlast : Phi (extmap σ₁ σ₂ T) (extmap σ₁ σ₂ T).length =
        SA (extmap σ₁ σ₂ T) (extmap σ₁ σ₂ T).length := by
      unfold Phi; rw [if_pos (SA_one_of_zero hX).symm]
    rw [hPhi2, hr1, Nat.add_sub_cancel, hlast, hPhi, hlen, SA_block h2 hδ hT hn1]
    exact ⟨hnb, (Finset.mem_Icc.1 hlow).1, rfl, (Finset.mem_Icc.1 (SA_mem T hn1)).1⟩

theorem phi_identity (h2 : 2 ≤ σ₂) (T : List ℕ) (hT : IsStr σ₁ T) :
    ∀ j : ℕ, 1 ≤ j → j ≤ T.length →
      (Phi T j : ℚ) =
        if Phi (extmap σ₁ σ₂ T) ((j - 1) * (2 * Nat.clog σ₂ σ₁ + 3) + 1) % (2 * Nat.clog σ₂ σ₁ + 3) = 1
        then ((Phi (extmap σ₁ σ₂ T) ((j - 1) * (2 * Nat.clog σ₂ σ₁ + 3) + 1) : ℚ) - 1) /
          (2 * Nat.clog σ₂ σ₁ + 3) + 1
        else ((Phi (extmap σ₁ σ₂ T) (extmap σ₁ σ₂ T).length : ℚ) - 1) /
          (2 * Nat.clog σ₂ σ₁ + 3) + 1 := by
  intro j hj1 hjn
  have hj : j ∈ Finset.Icc 1 T.length := Finset.mem_Icc.2 ⟨hj1, hjn⟩
  obtain ⟨hA, hB⟩ := phi_nat σ₁ σ₂ h2 rfl hT hj
  by_cases hr1 : ISA T j = 1
  · obtain ⟨hnb, hq1, hlast, hP⟩ := hB hr1
    rw [if_neg (not_mod_one hq1 hnb), hlast]
    exact cast_block _ _ _ hP rfl
  · obtain ⟨hq, hP⟩ := hA hr1
    rw [hq, if_pos (block_mod_one (by omega) _)]
    exact cast_block _ _ _ hP rfl

theorem block_lt {δ n P : ℕ} (hδ : 1 ≤ δ) (hP1 : 1 ≤ P) (hP : P ≤ n) :
    (P - 1) * δ + 1 < δ * (n + 1) := by
  have := Nat.mul_le_mul_right δ (show P - 1 + 1 ≤ n by omega)
  rw [add_mul, one_mul] at this
  rw [mul_comm δ, add_mul, one_mul]; omega

theorem phiInv_nat (h2 : 2 ≤ σ₂) (h12 : σ₂ ≤ σ₁) {δ : ℕ} (hδ : δ = 2 * Nat.clog σ₂ σ₁ + 3)
    {T : List ℕ} (hT : IsStr σ₁ T) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length) :
    (ISA T j < T.length →
      PhiInv (extmap σ₁ σ₂ (T ++ [0])) ((j - 1) * δ + 1) = (PhiInv T j - 1) * δ + 1 ∧
      (PhiInv T j - 1) * δ + 1 ≠ (extmap σ₁ σ₂ (T ++ [0])).length ∧ 1 ≤ PhiInv T j) ∧
    (¬ ISA T j < T.length →
      PhiInv (extmap σ₁ σ₂ (T ++ [0])) ((j - 1) * δ + 1) = (extmap σ₁ σ₂ (T ++ [0])).length ∧
      PhiInv (extmap σ₁ σ₂ (T ++ [0])) (δ * T.length + 1) = (PhiInv T j - 1) * δ + 1 ∧
      1 ≤ PhiInv T j) := by
  have hn : 1 ≤ T.length := (Finset.mem_Icc.1 hj).1.trans (Finset.mem_Icc.1 hj).2
  have hS : IsStr σ₁ (T ++ [0]) := by
    intro u hu; rw [List.mem_append] at hu
    rcases hu with hu | hu
    · exact hT u hu
    · simp at hu; omega
  have hSl : (T ++ [0]).length = T.length + 1 := by simp
  have hjS : j ∈ Finset.Icc 1 (T ++ [0]).length := by
    rw [hSl]; simp only [Finset.mem_Icc] at hj ⊢; omega
  have hlen := extmap_len' hδ (T ++ [0])
  rw [hSl] at hlen
  have hr := ISA_mem T hj
  obtain ⟨hra, hrb⟩ := Finset.mem_Icc.1 hr
  have hI := ISA_block h2 hδ hS j hjS
  rw [ISA_app0 T j hj, hSl] at hI
  obtain ⟨X, hX⟩ := extmap_ends σ₁ σ₂ (S := T ++ [0]) (by simp)
  have hSA1 := SA_one_of_zero hX
  have hPI2 : PhiInv (extmap σ₁ σ₂ (T ++ [0])) ((j - 1) * δ + 1) =
      if (δ - 1) * (T.length + 1) + (1 + ISA T j) < (extmap σ₁ σ₂ (T ++ [0])).length
      then SA (extmap σ₁ σ₂ (T ++ [0])) ((δ - 1) * (T.length + 1) + (1 + ISA T j) + 1)
      else SA (extmap σ₁ σ₂ (T ++ [0])) 1 := by
    unfold PhiInv; rw [hI]
  refine ⟨fun hrn => ?_, fun hrn => ?_⟩
  · have hr' : ISA T j + 1 ∈ Finset.Icc 1 T.length := by
      simp only [Finset.mem_Icc] at hr ⊢; omega
    have hr'' : 1 + (ISA T j + 1) ∈ Finset.Icc 1 (T ++ [0]).length := by
      rw [hSl]; simp only [Finset.mem_Icc] at hr ⊢; omega
    have hPI : PhiInv T j = SA T (ISA T j + 1) := by unfold PhiInv; rw [if_pos hrn]
    rw [hPI2, if_pos (by omega), show (δ - 1) * (T.length + 1) + (1 + ISA T j) + 1 =
      (δ - 1) * (T.length + 1) + (1 + (ISA T j + 1)) by omega]
    have := SA_block h2 hδ hS hr''
    rw [hSl] at this
    rw [this, SA_app0 T hr', hPI]
    have hm := Finset.mem_Icc.1 (SA_mem T hr')
    refine ⟨rfl, ?_, hm.1⟩
    rw [extmap_length, ← hδ, hSl]
    exact ne_of_lt (block_lt (by omega) hm.1 hm.2)
  · have hrn' : ISA T j = T.length := by
      simp only [Finset.mem_Icc] at hr; omega
    have hPI : PhiInv T j = SA T 1 := by unfold PhiInv; rw [if_neg hrn]
    have h1 : 1 ∈ Finset.Icc 1 T.length := Finset.mem_Icc.2 ⟨le_rfl, hn⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hPI2, if_neg (by omega), hSA1]
    · have hnS : T.length + 1 ∈ Finset.Icc 1 (T ++ [0]).length := by rw [hSl]; simp
      have hI' := ISA_block h2 hδ hS _ hnS
      rw [ISA_app0_last, hSl, Nat.add_sub_cancel, mul_comm T.length] at hI'
      rw [hPI]
      unfold PhiInv
      rw [hI', if_pos (by omega)]
      have h11 : 1 + 1 ∈ Finset.Icc 1 (T ++ [0]).length := by
        rw [hSl]; simp only [Finset.mem_Icc]; omega
      have := SA_block h2 hδ hS h11
      rw [hSl] at this
      rw [this, SA_app0 T h1]
    · rw [hPI]; exact (Finset.mem_Icc.1 (SA_mem T h1)).1

theorem phiInv_identity (h2 : 2 ≤ σ₂) (h12 : σ₂ ≤ σ₁) (T : List ℕ) (hT : IsStr σ₁ T) :
    ∀ j : ℕ, 1 ≤ j → j ≤ T.length →
      (PhiInv T j : ℚ) =
        if PhiInv (extmap σ₁ σ₂ (T ++ [0])) ((j - 1) * (2 * Nat.clog σ₂ σ₁ + 3) + 1) ≠
          (extmap σ₁ σ₂ (T ++ [0])).length
        then ((PhiInv (extmap σ₁ σ₂ (T ++ [0])) ((j - 1) * (2 * Nat.clog σ₂ σ₁ + 3) + 1) : ℚ) - 1) /
          (2 * Nat.clog σ₂ σ₁ + 3) + 1
        else ((PhiInv (extmap σ₁ σ₂ (T ++ [0])) ((2 * Nat.clog σ₂ σ₁ + 3) * T.length + 1) : ℚ) - 1) /
          (2 * Nat.clog σ₂ σ₁ + 3) + 1 := by
  intro j hj1 hjn
  have hj : j ∈ Finset.Icc 1 T.length := Finset.mem_Icc.2 ⟨hj1, hjn⟩
  obtain ⟨hA, hB⟩ := phiInv_nat σ₁ σ₂ h2 h12 rfl hT hj
  by_cases hrn : ISA T j < T.length
  · obtain ⟨hq, hne, hP⟩ := hA hrn
    rw [hq, if_pos hne]
    exact cast_block _ _ _ hP rfl
  · obtain ⟨hq, hq2, hP⟩ := hB hrn
    rw [hq, if_neg (not_not.2 rfl), hq2]
    exact cast_block _ _ _ hP rfl

theorem mul_pred_eq {δ p : ℕ} (hp : 1 ≤ p) : p * δ = (p - 1) * δ + δ := by
  rw [← Nat.succ_mul]; congr 1; omega

theorem lf_nat (h2 : 2 ≤ σ₂) {δ : ℕ} (hδ : δ = 2 * Nat.clog σ₂ σ₁ + 3) {T : List ℕ}
    (hT : IsStr σ₁ T) {i : ℕ} (hi : i ∈ Finset.Icc 1 T.length) :
    (LF (extmap σ₁ σ₂ T))^[δ] ((δ - 1) * T.length + i) = (δ - 1) * T.length + LF T i := by
  have hn : 1 ≤ T.length := (Finset.mem_Icc.1 hi).1.trans (Finset.mem_Icc.1 hi).2
  have hp := SA_mem T hi
  obtain ⟨hp1, hpn⟩ := Finset.mem_Icc.1 hp
  have hI := ISA_block h2 hδ hT _ hp
  rw [ISA_SA T hi] at hI
  rw [← hI]
  by_cases hpg : 1 < SA T i
  · have hlt : δ < (SA T i - 1) * δ + 1 := by
      have := mul_pred_eq (δ := δ) (show 1 ≤ SA T i - 1 by omega); omega
    rw [LF_iter _ (block_mem hδ hp) δ hlt]
    have hp' : SA T i - 1 ∈ Finset.Icc 1 T.length := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have := mul_pred_eq (δ := δ) (show 1 ≤ SA T i - 1 by omega)
    rw [show (SA T i - 1) * δ + 1 - δ = (SA T i - 1 - 1) * δ + 1 by omega,
      ISA_block h2 hδ hT _ hp']
    unfold LF; rw [if_pos hpg]
  · have hx1 : (SA T i - 1) * δ + 1 = 1 := by rw [show SA T i = 1 by omega]; simp
    have hT2 := extmap_length σ₁ σ₂ T
    rw [← hδ] at hT2
    have hδn : δ ≤ (extmap σ₁ σ₂ T).length := by
      rw [hT2]; exact Nat.le_mul_of_pos_right δ hn
    have hmem : (extmap σ₁ σ₂ T).length ∈ Finset.Icc 1 (extmap σ₁ σ₂ T).length :=
      Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
    have h1m : 1 ∈ Finset.Icc 1 (extmap σ₁ σ₂ T).length := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
    rw [hx1, show (LF (extmap σ₁ σ₂ T))^[δ] = (LF (extmap σ₁ σ₂ T))^[(δ - 1) + 1] by
      congr 1; omega, Function.iterate_succ_apply, LF_ISA _ h1m, if_neg (lt_irrefl 1),
      LF_iter _ hmem (δ - 1) (by omega)]
    have hn' : T.length ∈ Finset.Icc 1 T.length := Finset.mem_Icc.2 ⟨hn, le_rfl⟩
    have e : (extmap σ₁ σ₂ T).length - (δ - 1) = (T.length - 1) * δ + 1 := by
      rw [hT2, mul_comm, mul_pred_eq hn]; omega
    rw [e, ISA_block h2 hδ hT _ hn']
    unfold LF; rw [if_neg hpg]

theorem lfInv_nat (h2 : 2 ≤ σ₂) {δ : ℕ} (hδ : δ = 2 * Nat.clog σ₂ σ₁ + 3) {T : List ℕ}
    (hT : IsStr σ₁ T) {i : ℕ} (hi : i ∈ Finset.Icc 1 T.length) :
    (LFinv (extmap σ₁ σ₂ T))^[δ] ((δ - 1) * T.length + i) =
      (δ - 1) * T.length + LFinv T i := by
  have hn : 1 ≤ T.length := (Finset.mem_Icc.1 hi).1.trans (Finset.mem_Icc.1 hi).2
  have hp := SA_mem T hi
  obtain ⟨hp1, hpn⟩ := Finset.mem_Icc.1 hp
  have hI := ISA_block h2 hδ hT _ hp
  rw [ISA_SA T hi] at hI
  rw [← hI]
  have hT2 := extmap_length σ₁ σ₂ T
  rw [← hδ] at hT2
  have hmp := mul_pred_eq (δ := δ) hp1
  have c1 := mul_comm δ (SA T i)
  have c2 := mul_comm δ (SA T i - 1)
  have c3 := mul_comm δ T.length
  by_cases hpg : SA T i < T.length
  · have hle : (SA T i - 1) * δ + 1 + δ ≤ (extmap σ₁ σ₂ T).length := by
      have := Nat.mul_le_mul_right δ (show SA T i + 1 ≤ T.length by omega)
      rw [add_mul, one_mul] at this
      rw [hT2]; omega
    rw [LFinv_iter _ (block_mem hδ hp) δ hle]
    have hp' : SA T i + 1 ∈ Finset.Icc 1 T.length := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    rw [show (SA T i - 1) * δ + 1 + δ = (SA T i + 1 - 1) * δ + 1 by
      rw [Nat.add_sub_cancel, hmp]; omega, ISA_block h2 hδ hT _ hp']
    unfold LFinv; rw [if_pos hpg]
  · have hpe : SA T i = T.length := by omega
    have hle : (SA T i - 1) * δ + 1 + (δ - 1) = (extmap σ₁ σ₂ T).length := by
      rw [hT2, ← hpe]; omega
    have hmem : (extmap σ₁ σ₂ T).length ∈ Finset.Icc 1 (extmap σ₁ σ₂ T).length :=
      Finset.mem_Icc.2 ⟨by rw [← hle]; omega, le_rfl⟩
    rw [show (LFinv (extmap σ₁ σ₂ T))^[δ] = (LFinv (extmap σ₁ σ₂ T))^[(δ - 1) + 1] by
      congr 1; omega, Function.iterate_succ_apply', LFinv_iter _ (block_mem hδ hp) (δ - 1) hle.le,
      hle, LFinv_ISA _ hmem, if_neg (lt_irrefl _)]
    have h1 : 1 ∈ Finset.Icc 1 T.length := Finset.mem_Icc.2 ⟨le_rfl, hn⟩
    have := ISA_block h2 hδ hT 1 h1
    simp only [Nat.sub_self, zero_mul, zero_add] at this
    rw [this]
    unfold LFinv; rw [if_neg hpg]

theorem lcp_nat (h2 : 2 ≤ σ₂) {δ : ℕ} (hδ : δ = 2 * Nat.clog σ₂ σ₁ + 3) {T : List ℕ}
    (hT : IsStr σ₁ T) {i : ℕ} (hi : i ∈ Finset.Icc 1 T.length) :
    LCP T i = LCP (extmap σ₁ σ₂ T) ((δ - 1) * T.length + i) / δ := by
  have hn : 1 ≤ T.length := (Finset.mem_Icc.1 hi).1.trans (Finset.mem_Icc.1 hi).2
  have hΔ : 1 ≤ (δ - 1) * T.length := one_le_Delta (by omega) hn
  obtain ⟨hi1, hin⟩ := Finset.mem_Icc.1 hi
  unfold LCP
  rw [if_neg (show ¬ (δ - 1) * T.length + i ≤ 1 by omega)]
  by_cases h1 : i = 1
  · subst h1
    rw [if_pos le_rfl, Nat.add_sub_cancel]
    have h1m : 1 ∈ Finset.Icc 1 T.length := Finset.mem_Icc.2 ⟨le_rfl, hn⟩
    obtain ⟨hlow, hnb⟩ := SA_low h2 hδ hT (i := (δ - 1) * T.length) hΔ le_rfl
    generalize SA (extmap σ₁ σ₂ T) ((δ - 1) * T.length) = x at hlow hnb ⊢
    rw [hδ] at hnb
    obtain ⟨U, R, hUR, hU, hu⟩ := suffix_nonblock σ₁ σ₂ h2 T hlow hnb
    have hp := SA_mem T h1m
    have hsb := suffix_block σ₁ σ₂ T (Finset.mem_Icc.1 hp).1
    rw [← hδ] at hsb
    rw [SA_block h2 hδ hT h1m, LCE_def, hUR, hsb,
      suffix_cons T (Finset.mem_Icc.1 hp).1 (Finset.mem_Icc.1 hp).2, extmap_cons, extmapSym_eq,
      List.append_assoc]
    exact (Nat.div_eq_of_lt (lt_of_le_of_lt (lt_rep (σ₂ - 1) (by omega) _ U R _ hU hu).2
      (by omega))).symm
  · rw [if_neg (by omega)]
    have hi' : i - 1 ∈ Finset.Icc 1 T.length := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    rw [show (δ - 1) * T.length + i - 1 = (δ - 1) * T.length + (i - 1) by omega,
      SA_block h2 hδ hT hi', SA_block h2 hδ hT hi, LCE_def, LCE_def]
    have hs1 := suffix_block σ₁ σ₂ T (Finset.mem_Icc.1 (SA_mem T hi')).1
    have hs2 := suffix_block σ₁ σ₂ T (Finset.mem_Icc.1 (SA_mem T hi)).1
    rw [← hδ] at hs1 hs2
    rw [hs1, hs2]
    have := lcp_extmap σ₁ σ₂ h2 _ _ (isStr_suffix hT (SA T (i - 1))) (isStr_suffix hT (SA T i))
    rw [← hδ] at this
    exact this.symm

theorem plcp_nat (h2 : 2 ≤ σ₂) {δ : ℕ} (hδ : δ = 2 * Nat.clog σ₂ σ₁ + 3) {T : List ℕ}
    (hT : IsStr σ₁ T) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length) :
    PLCP T j = PLCP (extmap σ₁ σ₂ T) ((j - 1) * δ + 1) / δ := by
  unfold PLCP
  rw [ISA_block h2 hδ hT j hj]
  exact lcp_nat σ₁ σ₂ h2 hδ hT (ISA_mem T hj)

theorem lf_identity (h2 : 2 ≤ σ₂) (T : List ℕ) (hT : IsStr σ₁ T) :
    ∀ i : ℕ, 1 ≤ i → i ≤ T.length →
      (LF T i : ℤ) = ((LF (extmap σ₁ σ₂ T))^[(2 * Nat.clog σ₂ σ₁ + 3)]
        (((2 * Nat.clog σ₂ σ₁ + 3) - 1) * T.length + i) : ℤ) -
          (((2 * Nat.clog σ₂ σ₁ + 3) - 1) * T.length : ℕ) := by
  intro i hi1 hin
  rw [lf_nat σ₁ σ₂ h2 rfl hT (Finset.mem_Icc.2 ⟨hi1, hin⟩)]
  push_cast; ring

theorem lfInv_identity (h2 : 2 ≤ σ₂) (T : List ℕ) (hT : IsStr σ₁ T) :
    ∀ i : ℕ, 1 ≤ i → i ≤ T.length →
      (LFinv T i : ℤ) =
        ((LFinv (extmap σ₁ σ₂ T))^[(2 * Nat.clog σ₂ σ₁ + 3)]
          (((2 * Nat.clog σ₂ σ₁ + 3) - 1) * T.length + i) : ℤ) -
            (((2 * Nat.clog σ₂ σ₁ + 3) - 1) * T.length : ℕ) := by
  intro i hi1 hin
  rw [lfInv_nat σ₁ σ₂ h2 rfl hT (Finset.mem_Icc.2 ⟨hi1, hin⟩)]
  push_cast; ring

theorem lcp_identity (h2 : 2 ≤ σ₂) (T : List ℕ) (hT : IsStr σ₁ T) :
    ∀ i : ℕ, 1 ≤ i → i ≤ T.length →
      LCP T i = LCP (extmap σ₁ σ₂ T) (((2 * Nat.clog σ₂ σ₁ + 3) - 1) * T.length + i) /
        (2 * Nat.clog σ₂ σ₁ + 3) :=
  fun i hi1 hin => lcp_nat σ₁ σ₂ h2 rfl hT (Finset.mem_Icc.2 ⟨hi1, hin⟩)

theorem plcp_identity (h2 : 2 ≤ σ₂) (T : List ℕ) (hT : IsStr σ₁ T) :
    ∀ j : ℕ, 1 ≤ j → j ≤ T.length →
      PLCP T j = PLCP (extmap σ₁ σ₂ T) ((j - 1) * (2 * Nat.clog σ₂ σ₁ + 3) + 1) /
        (2 * Nat.clog σ₂ σ₁ + 3) :=
  fun j hj1 hjn => plcp_nat σ₁ σ₂ h2 rfl hT (Finset.mem_Icc.2 ⟨hj1, hjn⟩)

end Identities

end CentralStrQ.Supplement.ExtmapMath

open CentralStrQ CentralStrQ.Supplement ConstTimeISA.Main CentralStrQ.Supplement.ExtmapMath

theorem solution (σ₁ σ₂ : ℕ) (h2 : 2 ≤ σ₂) (h12 : σ₂ ≤ σ₁) (T₁ : List ℕ) (hne : T₁ ≠ [])
    (hT : IsStr σ₁ T₁) :
    ∀ j : ℕ, 1 ≤ j → j ≤ T₁.length →
      (PhiInv T₁ j : ℚ) =
        if PhiInv (extmap σ₁ σ₂ (T₁ ++ [0])) ((j - 1) * (2 * Nat.clog σ₂ σ₁ + 3) + 1) ≠ (extmap σ₁ σ₂ (T₁ ++ [0])).length
        then ((PhiInv (extmap σ₁ σ₂ (T₁ ++ [0])) ((j - 1) * (2 * Nat.clog σ₂ σ₁ + 3) + 1) : ℚ) - 1) / (2 * Nat.clog σ₂ σ₁ + 3) + 1
        else ((PhiInv (extmap σ₁ σ₂ (T₁ ++ [0])) ((2 * Nat.clog σ₂ σ₁ + 3) * T₁.length + 1) : ℚ) - 1) / (2 * Nat.clog σ₂ σ₁ + 3) + 1 :=
  phiInv_identity σ₁ σ₂ h2 h12 T₁ hT
