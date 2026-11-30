-- Prove2me | solution 1 for CentralStrQ.Supplement.lemma_7_23
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:29:48.708068+00:00
-- url     : https://prove2.me/submissions/5ea07727-1169-4eb5-ab28-0a1db40a4550

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_40.hex_51.Def_CentralStrQ_PLCPBitvector
import Definitions.hex_d5.hex_40.Def_CentralStrQ_LCPProfile
import Definitions.hex_a5.hex_c0.Def_CentralStrQ_SyncSet
import Definitions.hex_eb.hex_54.Def_ConstTimeISA_Main_Prefix
import Definitions.hex_28.hex_ac.Def_CentralStrQ_Supplement_TextArrays
import Definitions.hex_ec.hex_d2.Def_CentralStrQ_Supplement_PrefixQueries
import Definitions.hex_e1.hex_c6.Def_CentralStrQ_Supp_SeqToStr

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

namespace CentralStrQ

section Gen
variable {α : Type} [LinearOrder α]

theorem append_lt_append_left_iff : ∀ (X : List α) {A B : List α}, X ++ A < X ++ B ↔ A < B
  | [], _, _ => Iff.rfl
  | x :: X, A, B => by
    simp only [List.cons_append, List.cons_lt_cons_iff, lt_irrefl, false_or, true_and]
    exact append_lt_append_left_iff X

theorem lcp_append_left : ∀ (X A B : List α), lcp (X ++ A) (X ++ B) = X.length + lcp A B
  | [], A, B => by simp
  | x :: X, A, B => by
    simp only [List.cons_append, lcp_cons_cons, if_true, lcp_append_left X A B, List.length_cons]
    omega

theorem prefix_of_le_of_le {D Y Z : List α} (h1 : D ≤ Y) (h2 : Y ≤ Z) (h : D <+: Z) : D <+: Y := by
  have e := lcp_triple h1 h2
  rw [(lcp_eq_length_left_iff D Z).2 h] at e
  have := lcp_le_length_left D Y
  exact (lcp_eq_length_left_iff D Y).1 (by omega)

theorem suffix_add (T : List α) {x : ℕ} (hx : 1 ≤ x) (t : ℕ) :
    suffix T (x + t) = (suffix T x).drop t := by
  unfold suffix; rw [List.drop_drop]; congr 1; omega

theorem factor_eq_take (T : List α) (x m : ℕ) : factor T x (x + m) = (suffix T x).take m := by
  unfold factor suffix; congr 1; omega

theorem factor_append (T : List α) {a b c : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    factor T a b ++ factor T b c = factor T a c := by
  unfold factor
  have : c - a = (b - a) + (c - b) := by omega
  rw [this, List.take_add, List.drop_drop]
  congr 3; omega

theorem factor_length (T : List α) (a b : ℕ) :
    (factor T a b).length = min (b - a) (T.length - (a - 1)) := by
  simp [factor]

theorem window_eq (T : List α) {D : List α} {q : ℕ} (hq : 1 ≤ q) (hD : D <+: suffix T q)
    {t m : ℕ} (htm : t + m ≤ D.length) :
    factor T (q + t) (q + t + m) = (D.take (t + m)).drop t := by
  have e : (suffix T q).take (t + m) = D.take (t + m) := by
    obtain ⟨u, hu⟩ := hD; rw [← hu, List.take_append_of_le_length htm]
  rw [factor_eq_take, suffix_add T hq, List.take_drop, e]

theorem occ_shift (T : List α) {q q' δ : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hl : δ ≤ (suffix T q).length) (hl' : δ ≤ (suffix T q').length)
    (he : (suffix T q).take δ = (suffix T q').take δ) :
    LCE T q q' = δ + LCE T (q + δ) (q' + δ) ∧
      (suffix T q < suffix T q' ↔ suffix T (q + δ) < suffix T (q' + δ)) := by
  have e1 : suffix T q = (suffix T q).take δ ++ suffix T (q + δ) := by
    rw [suffix_add T hq, List.take_append_drop]
  have e2 : suffix T q' = (suffix T q).take δ ++ suffix T (q' + δ) := by
    rw [he, suffix_add T hq', List.take_append_drop]
  have hlen : ((suffix T q).take δ).length = δ := by simp; omega
  constructor
  · rw [LCE_def, LCE_def, e1, e2, lcp_append_left, hlen]
  · conv_lhs => rw [e1, e2]
    exact append_lt_append_left_iff _

end Gen

section Lex
variable {α : Type} [LinearOrder α]

theorem lexSorted_perm (T : List α) (S : Finset ℕ) :
    (lexSorted T S).Perm ((List.range (S.sup id + 1)).filter (· ∈ S)) := by
  unfold lexSorted; exact List.perm_insertionSort _ _

theorem mem_lexSorted (T : List α) (S : Finset ℕ) {x : ℕ} : x ∈ lexSorted T S ↔ x ∈ S := by
  rw [(lexSorted_perm T S).mem_iff]
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro hx; exact ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id) hx), hx⟩

theorem lexSorted_nodup (T : List α) (S : Finset ℕ) : (lexSorted T S).Nodup :=
  (lexSorted_perm T S).nodup_iff.2 (List.nodup_range.filter _)

theorem length_lexSorted (T : List α) (S : Finset ℕ) : (lexSorted T S).length = S.card := by
  have : (lexSorted T S).toFinset = S := by ext; simp [mem_lexSorted]
  rw [← List.toFinset_card_of_nodup (lexSorted_nodup T S), this]

theorem lexSorted_pairwise (T : List α) (S : Finset ℕ) :
    (lexSorted T S).Pairwise (fun a b => suffix T a ≤ suffix T b) := by
  have : Std.Total (fun a b : ℕ => suffix T a ≤ suffix T b) := ⟨fun a b => le_total _ _⟩
  have : IsTrans ℕ (fun a b : ℕ => suffix T a ≤ suffix T b) := ⟨fun _ _ _ => le_trans⟩
  unfold lexSorted; exact List.pairwise_insertionSort _ _

theorem sAt_eq (T : List α) (S : Finset ℕ) {i : ℕ} (hi : i ∈ Finset.Icc 1 S.card) :
    sAt T S i = (lexSorted T S)[i - 1]'(by rw [length_lexSorted]; simp at hi; omega) := by
  unfold sAt; rw [List.getD_eq_getElem]

theorem sAt_mem (T : List α) (S : Finset ℕ) {i : ℕ} (hi : i ∈ Finset.Icc 1 S.card) :
    sAt T S i ∈ S := by
  rw [sAt_eq T S hi, ← mem_lexSorted T S]; exact List.getElem_mem _

theorem exists_sAt (T : List α) (S : Finset ℕ) {x : ℕ} (hx : x ∈ S) :
    ∃ i ∈ Finset.Icc 1 S.card, sAt T S i = x := by
  rw [← mem_lexSorted T S, List.mem_iff_getElem] at hx
  obtain ⟨n, hn, rfl⟩ := hx
  have hn' := hn; rw [length_lexSorted] at hn'
  refine ⟨n + 1, by simp; omega, ?_⟩
  rw [sAt_eq T S (by simp; omega)]; rfl

theorem sAt_inj (T : List α) (S : Finset ℕ) {i i' : ℕ} (hi : i ∈ Finset.Icc 1 S.card)
    (hi' : i' ∈ Finset.Icc 1 S.card) (h : sAt T S i = sAt T S i') : i = i' := by
  rw [sAt_eq T S hi, sAt_eq T S hi'] at h
  have := (List.Nodup.getElem_inj_iff (lexSorted_nodup T S)).1 h
  simp at hi hi'; omega

theorem sAt_le_of_le (T : List α) (S : Finset ℕ) {i i' : ℕ} (hi : i ∈ Finset.Icc 1 S.card)
    (hi' : i' ∈ Finset.Icc 1 S.card) (h : i ≤ i') : suffix T (sAt T S i) ≤ suffix T (sAt T S i') := by
  rcases eq_or_lt_of_le h with rfl | h
  · exact le_rfl
  rw [sAt_eq T S hi, sAt_eq T S hi']
  exact List.pairwise_iff_getElem.1 (lexSorted_pairwise T S) _ _ _ _ (by simp at hi hi'; omega)

theorem sAt_lt_iff (T : List α) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (T.length + 1)) {i i' : ℕ}
    (hi : i ∈ Finset.Icc 1 S.card) (hi' : i' ∈ Finset.Icc 1 S.card) :
    i < i' ↔ suffix T (sAt T S i) < suffix T (sAt T S i') := by
  have hne : ∀ {a b : ℕ}, a ∈ Finset.Icc 1 S.card → b ∈ Finset.Icc 1 S.card → a ≠ b →
      suffix T (sAt T S a) ≠ suffix T (sAt T S b) := by
    intro a b ha hb hab e
    have h1 := Finset.mem_Icc.1 (hS (sAt_mem T S ha))
    have h2 := Finset.mem_Icc.1 (hS (sAt_mem T S hb))
    exact hab (sAt_inj T S ha hb (suffix_inj h1.1 h1.2 h2.1 h2.2 e))
  constructor
  · intro h
    exact lt_of_le_of_ne (sAt_le_of_le T S hi hi' h.le) (hne hi hi' (by omega))
  · intro h
    by_contra hc
    exact absurd h (not_lt.2 (sAt_le_of_le T S hi' hi (by omega)))

end Lex

section Owned
variable {α : Type} [LinearOrder α]

theorem mem_Icc_labelStart_iff (S : Finset ℕ) (τ s j : ℕ) :
    j ∈ Finset.Icc (max (sMinus S s) (s - τ) + 1) s ↔
      1 ≤ j ∧ j ≤ s ∧ s < j + τ ∧ ∀ x ∈ S, x < s → x < j := by
  have key : sMinus S s < j ↔ 0 < j ∧ ∀ x ∈ S, x < s → x < j := by
    by_cases hj : 0 < j
    · unfold sMinus
      rw [Finset.sup_lt_iff (bot_lt_iff_ne_bot.2 (by simp; omega))]
      simp only [Finset.mem_filter, id]
      exact ⟨fun h => ⟨hj, fun x hx hxs => h x ⟨hx, hxs⟩⟩, fun h x hx => h.2 x hx.1 hx.2⟩
    · constructor
      · intro h; omega
      · intro h; omega
  rw [Finset.mem_Icc, Nat.add_one_le_iff, max_lt_iff, key]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨h1, h4, by omega, h2⟩
  · rintro ⟨h1, h4, h3, h2⟩; exact ⟨⟨⟨h1, h2⟩, by omega⟩, h4⟩

theorem mem_owned_iff (T : List α) (τ : ℕ) (S : Finset ℕ) (i j : ℕ) :
    j ∈ owned T τ S i ↔ 1 ≤ j ∧ j ≤ sAt T S i ∧ sAt T S i < j + τ ∧
      ∀ x ∈ S, x < sAt T S i → x < j := by
  unfold owned labelStart; exact mem_Icc_labelStart_iff S τ _ j

theorem one_le_labelStart (T : List α) (τ : ℕ) (S : Finset ℕ) (i : ℕ) : 1 ≤ labelStart T τ S i := by
  unfold labelStart; omega

theorem owned_disjoint (T : List α) (τ : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (T.length + 1))
    {i i' : ℕ} (hi : i ∈ Finset.Icc 1 S.card) (hi' : i' ∈ Finset.Icc 1 S.card) (hne : i ≠ i') :
    Disjoint (owned T τ S i) (owned T τ S i') := by
  rw [Finset.disjoint_left]
  intro j h1 h2
  rw [mem_owned_iff] at h1 h2
  have m1 := sAt_mem T S hi
  have m2 := sAt_mem T S hi'
  have : sAt T S i = sAt T S i' := by
    rcases lt_trichotomy (sAt T S i) (sAt T S i') with h | h | h
    · have := h2.2.2.2 _ m1 h; omega
    · exact h
    · have := h1.2.2.2 _ m2 h; omega
  have hsuf : ∀ {a b : ℕ}, a ∈ Finset.Icc 1 S.card → b ∈ Finset.Icc 1 S.card →
      sAt T S a = sAt T S b → a = b := fun ha hb e => sAt_inj T S ha hb e
  exact hne (hsuf hi hi' this)

theorem biUnion_owned (T : List α) (τ : ℕ) (S : Finset ℕ) (hsync : IsSyncSet τ T S) :
    (Finset.Icc 1 S.card).biUnion (fun i => owned T τ S i ∩ Finset.Icc 1 (T.length + 2 - 3 * τ)) =
      Finset.Icc 1 (T.length + 2 - 3 * τ) \ periodicPositions τ T := by
  obtain ⟨_, _, _, _, _, hdens⟩ := hsync
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · rintro ⟨i, hi, hjo, hjI⟩
    refine ⟨hjI, fun hR => ?_⟩
    have e := (hdens j hjI).2 hR
    rw [mem_owned_iff] at hjo
    have : sAt T S i ∈ S ∩ Finset.Ico j (j + τ) :=
      Finset.mem_inter.2 ⟨sAt_mem T S hi, Finset.mem_Ico.2 ⟨hjo.2.1, hjo.2.2.1⟩⟩
    rw [e] at this; simp at this
  · rintro ⟨hjI, hR⟩
    have hne : (S ∩ Finset.Ico j (j + τ)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; exact fun e => hR ((hdens j hjI).1 e)
    obtain ⟨x, hx⟩ := hne
    rw [Finset.mem_inter, Finset.mem_Ico] at hx
    have hF : (S.filter (j ≤ ·)).Nonempty := ⟨x, Finset.mem_filter.2 ⟨hx.1, hx.2.1⟩⟩
    set s := (S.filter (j ≤ ·)).min' hF with hs
    have hsm := Finset.min'_mem _ hF
    rw [← hs, Finset.mem_filter] at hsm
    have hsx : s ≤ x := Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hx.1, hx.2.1⟩)
    obtain ⟨i, hi, hsi⟩ := exists_sAt T S hsm.1
    refine ⟨i, hi, ?_, hjI⟩
    rw [mem_owned_iff, hsi]
    refine ⟨(Finset.mem_Icc.1 hjI).1, hsm.2, by omega, fun y hy hys => ?_⟩
    by_contra hc
    have : s ≤ y := Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hy, by omega⟩)
    omega

theorem strAt_labels (T : List α) (τ : ℕ) (S : Finset ℕ) {i : ℕ} (hi : i ∈ Finset.Icc 1 S.card) :
    strAt (labels T τ S) i = (factor T (labelStart T τ S i) (sAt T S i + 2 * τ)).reverse := by
  simp at hi
  unfold strAt labels
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range']
  rw [show 1 + 1 * (i - 1) = i by omega]

theorem seqAt_cappedLCE (T : List α) (S : Finset ℕ) (C : ℕ) {x : ℕ}
    (hx : x ∈ Finset.Icc 1 (S.card - 1)) :
    seqAt (cappedLCE T S C) x = min C (LCE T (sAt T S x) (sAt T S (x + 1))) := by
  simp at hx
  unfold seqAt cappedLCE
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range']
  congr 3 <;> omega

theorem rangeMin_single (A : List ℕ) (h : ℕ) : rangeMin A h (h + 1) = seqAt A h := by
  unfold rangeMin
  rw [dif_pos (by simp)]
  simp

theorem rangeMin_succ (A : List ℕ) {h i : ℕ} (hhi : h < i) :
    rangeMin A h (i + 1) = min (rangeMin A h i) (seqAt A i) := by
  unfold rangeMin
  have hne : (Finset.Ico h i).Nonempty := ⟨h, by simp; omega⟩
  rw [dif_pos hne, dif_pos ⟨h, by simp; omega⟩]
  have e : Finset.Ico h (i + 1) = insert i (Finset.Ico h i) := by
    ext x; simp; omega
  simp only [e]
  rw [Finset.inf'_insert hne]
  exact min_comm _ _

theorem rangeMin_cappedLCE (T : List α) (S : Finset ℕ) (C : ℕ)
    (hS : S ⊆ Finset.Icc 1 (T.length + 1)) {h i : ℕ} (hh : 1 ≤ h) (hhi : h < i)
    (hik : i ≤ S.card) :
    rangeMin (cappedLCE T S C) h i = min C (LCE T (sAt T S h) (sAt T S i)) := by
  induction i, hhi using Nat.le_induction with
  | base =>
    rw [rangeMin_single, seqAt_cappedLCE T S C (by simp; omega)]
  | succ n hn ih =>
    rw [rangeMin_succ _ (by omega), ih (by omega), seqAt_cappedLCE T S C (by simp; omega)]
    have hmem : ∀ x, 1 ≤ x → x ≤ S.card → x ∈ Finset.Icc 1 S.card := fun x a b => by simp; omega
    have e := lcp_triple (sAt_le_of_le T S (hmem h hh (by omega)) (hmem n (by omega) (by omega))
      (by omega : h ≤ n))
      (sAt_le_of_le T S (hmem n (by omega) (by omega)) (hmem (n + 1) (by omega) hik) (by omega))
    rw [LCE_def, LCE_def, LCE_def, e]
    omega

end Owned

section Occ
variable {α : Type} [LinearOrder α]

theorem occ_to_label (T : List α) (τ : ℕ) (S : Finset ℕ) (hsync : IsSyncSet τ T S) {i j : ℕ}
    (hi : i ∈ Finset.Icc 1 S.card) (hj : j ∈ owned T τ S i) {q : ℕ} (hq1 : 1 ≤ q)
    (hq : factor T j (sAt T S i + 2 * τ) <+: suffix T q) :
    ∃ h ∈ Finset.Icc 1 S.card, sAt T S h = q + (sAt T S i - j) ∧ q ∈ owned T τ S h ∧
      (factor T j (sAt T S i + 2 * τ)).reverse <+: strAt (labels T τ S) h := by
  obtain ⟨_, _, _, hSsub, hcons, _⟩ := hsync
  have hsS := sAt_mem T S hi
  have hs := Finset.mem_Icc.1 (hSsub hsS)
  have hjo := (mem_owned_iff T τ S i j).1 hj
  set s := sAt T S i with hsdef
  set δ := s - j with hδ
  set D := factor T j (s + 2 * τ) with hD
  have hDj : D = (suffix T j).take (2 * τ + δ) := by
    rw [hD, ← factor_eq_take]; congr 1; omega
  have hDlen : D.length = 2 * τ + δ := by
    rw [hDj, List.length_take, suffix_length]; omega
  have hDpre : D <+: suffix T j := by rw [hDj]; exact List.take_prefix _ _
  have hqlen := hq.length_le
  rw [hDlen, suffix_length] at hqlen
  have hwin : ∀ t, t ≤ δ → (q + t ∈ S ↔ j + t ∈ S) := by
    intro t ht
    apply hcons
    · simp; omega
    · simp; omega
    · rw [window_eq T hq1 hq (by omega), window_eq T hjo.1 hDpre (by omega)]
  have hqδ : q + δ ∈ S := (hwin δ le_rfl).2 (by rw [show j + δ = s by omega]; exact hsS)
  have hgap : ∀ x ∈ S, x < q + δ → x < q := by
    intro x hx hxl
    by_contra hc
    have hx' := (hwin (x - q) (by omega)).1 (by rw [show q + (x - q) = x by omega]; exact hx)
    have := hjo.2.2.2 _ hx' (by omega)
    omega
  obtain ⟨h, hh, hsh⟩ := exists_sAt T S hqδ
  have hqo : q ∈ owned T τ S h := by
    rw [mem_owned_iff, hsh]; exact ⟨hq1, by omega, by omega, hgap⟩
  refine ⟨h, hh, hsh, hqo, ?_⟩
  rw [strAt_labels T τ S hh]
  have ha := (Finset.mem_Icc.1 hqo).1
  rw [← factor_append T (one_le_labelStart T τ S h) ha (by omega)]
  have : factor T q (sAt T S h + 2 * τ) = D := by
    rw [hsh, show q + δ + 2 * τ = q + (2 * τ + δ) by omega, factor_eq_take, ← hDlen,
      ← List.prefix_iff_eq_take.1 hq]
  rw [this, List.reverse_append]
  exact List.prefix_append _ _

theorem label_to_occ (T : List α) (τ : ℕ) (S : Finset ℕ) (hsync : IsSyncSet τ T S) {i j : ℕ}
    (hi : i ∈ Finset.Icc 1 S.card) (hj : j ∈ owned T τ S i) {h : ℕ}
    (hh : h ∈ Finset.Icc 1 S.card)
    (hpre : (factor T j (sAt T S i + 2 * τ)).reverse <+: strAt (labels T τ S) h) :
    sAt T S i - j + 1 ≤ sAt T S h ∧
      factor T j (sAt T S i + 2 * τ) <+: suffix T (sAt T S h - (sAt T S i - j)) := by
  obtain ⟨_, _, _, hSsub, _, _⟩ := hsync
  have hs := Finset.mem_Icc.1 (hSsub (sAt_mem T S hi))
  have hsh := Finset.mem_Icc.1 (hSsub (sAt_mem T S hh))
  have hjo := (mem_owned_iff T τ S i j).1 hj
  set s := sAt T S i with hsdef
  set δ := s - j with hδ
  set D := factor T j (s + 2 * τ) with hD
  have hDj : D = (suffix T j).take (2 * τ + δ) := by
    rw [hD, ← factor_eq_take]; congr 1; omega
  have hDlen : D.length = 2 * τ + δ := by
    rw [hDj, List.length_take, suffix_length]; omega
  rw [strAt_labels T τ S hh, List.reverse_prefix] at hpre
  have hl := hpre.length_le
  rw [hDlen, factor_length] at hl
  have ha1 := one_le_labelStart T τ S h
  set a := labelStart T τ S h
  set sh := sAt T S h
  have hle : a + δ ≤ sh := by omega
  refine ⟨by omega, ?_⟩
  rw [← factor_append T ha1 (by omega : a ≤ sh - δ) (by omega : sh - δ ≤ sh + 2 * τ)] at hpre
  obtain ⟨u, hu⟩ := hpre
  have hlen2 : D.length = (factor T (sh - δ) (sh + 2 * τ)).length := by
    rw [hDlen, factor_length]; omega
  have e := (List.append_inj' hu hlen2).2
  rw [e, show sh + 2 * τ = (sh - δ) + (2 * τ + δ) by omega, factor_eq_take]
  exact List.take_prefix _ _

end Occ

section Part2
variable {α : Type} [LinearOrder α]

theorem owned_profile (T : List α) (τ : ℕ) (S : Finset ℕ) (C : ℕ) (hsync : IsSyncSet τ T S)
    (hC : 2 * τ ≤ C) :
    ∀ i ∈ Finset.Icc 1 S.card, ∀ j ∈ owned T τ S i,
      (j = SA T (rangeBeg (factor T j (sAt T S i + 2 * τ)) T + 1) →
        profile (cappedLCE T S C) (labels T τ S) i (2 * τ + (sAt T S i - j)) = 0 ∧
        PLCP T j < 2 * τ + (sAt T S i - j)) ∧
      (j ≠ SA T (rangeBeg (factor T j (sAt T S i + 2 * τ)) T + 1) →
        ((profile (cappedLCE T S C) (labels T τ S) i (2 * τ + (sAt T S i - j)) : ℕ) : ℤ) =
          min (C : ℤ) ((PLCP T j : ℤ) - ((sAt T S i - j : ℕ) : ℤ)) ∧
        2 * τ ≤ profile (cappedLCE T S C) (labels T τ S) i (2 * τ + (sAt T S i - j))) := by
  intro i hi j hj
  have hsync' := hsync
  obtain ⟨_, hτ1, _, hSsub, _, _⟩ := hsync'
  have hS1 : S ⊆ Finset.Icc 1 (T.length + 1) := by
    intro x hx; have := Finset.mem_Icc.1 (hSsub hx); simp; omega
  have hik := Finset.mem_Icc.1 hi
  have hsS := sAt_mem T S hi
  have hs := Finset.mem_Icc.1 (hSsub hsS)
  have hjo := (mem_owned_iff T τ S i j).1 hj
  have hoT := fun q => occ_to_label T τ S hsync hi hj (q := q)
  have hloT := fun h => label_to_occ T τ S hsync hi hj (h := h)
  have hpre_i : (factor T j (sAt T S i + 2 * τ)).reverse <+: strAt (labels T τ S) i := by
    obtain ⟨h, _, hsh, _, hpr⟩ := hoT j hjo.1 (by
      rw [show sAt T S i + 2 * τ = j + (sAt T S i + 2 * τ - j) by omega, factor_eq_take]
      exact List.take_prefix _ _)
    have : h = i := sAt_inj T S (by assumption) hi (by rw [hsh]; omega)
    subst this; exact hpr
  set W := labels T τ S with hW
  set A := cappedLCE T S C with hA
  set s := sAt T S i with hsdef
  set δ := s - j with hδ
  set D := factor T j (s + 2 * τ) with hD
  have hDj : D = (suffix T j).take (2 * τ + δ) := by
    rw [hD, ← factor_eq_take]; congr 1; omega
  have hDlen : D.length = 2 * τ + δ := by
    rw [hDj, List.length_take, suffix_length]; omega
  have hDpre : D <+: suffix T j := by rw [hDj]; exact List.take_prefix _ _
  have hjN : j ∈ Finset.Icc 1 T.length := by simp; omega
  have hjδ : j + δ = s := by omega

  have occN : ∀ q, 1 ≤ q → D <+: suffix T q → q ∈ Finset.Icc 1 T.length := by
    intro q hq1 hq
    have := hq.length_le; rw [hDlen, suffix_length] at this; simp; omega

  have pre_of_lce : ∀ q, 2 * τ + δ ≤ LCE T q j → D <+: suffix T q := by
    intro q hl
    obtain ⟨_, _, e⟩ := (le_lcp_iff _ _ _).1 hl
    rw [hDj, ← e]; exact List.take_prefix _ _

  have shift : ∀ q q', 1 ≤ q → D <+: suffix T q → 1 ≤ q' → D <+: suffix T q' →
      LCE T q q' = δ + LCE T (q + δ) (q' + δ) ∧
        (suffix T q < suffix T q' ↔ suffix T (q + δ) < suffix T (q' + δ)) := by
    intro q q' hq1 hq hq1' hq'
    have l1 := hq.length_le; have l2 := hq'.length_le
    rw [hDlen] at l1 l2
    refine occ_shift T hq1 hq1' (by omega) (by omega) ?_
    obtain ⟨u, hu⟩ := hq; obtain ⟨u', hu'⟩ := hq'
    rw [← hu, ← hu', List.take_append_of_le_length (by omega),
      List.take_append_of_le_length (by omega)]

  have hX : (strAt W i).take (2 * τ + δ) = D.reverse := by
    obtain ⟨u, hu⟩ := hpre_i
    rw [← hu, List.take_left' (by rw [List.length_reverse, hDlen])]

  have lab_lt : ∀ h ∈ Finset.Icc 1 S.card, D.reverse <+: strAt W h → h < i →
      1 ≤ sAt T S h - δ ∧ D <+: suffix T (sAt T S h - δ) ∧
        suffix T (sAt T S h - δ) < suffix T j ∧ sAt T S h - δ + δ = sAt T S h := by
    intro h hh hpr hlt
    obtain ⟨h1, h2⟩ := hloT h hh hpr
    refine ⟨by omega, h2, ?_, by omega⟩
    rw [(shift _ _ (by omega) h2 hjo.1 hDpre).2, show sAt T S h - δ + δ = sAt T S h by omega, hjδ]
    exact (sAt_lt_iff T S hS1 hh hi).1 hlt

  have occ_lt : ∀ q, 1 ≤ q → D <+: suffix T q → suffix T q < suffix T j →
      ∃ h ∈ Finset.Icc 1 S.card, h < i ∧ sAt T S h = q + δ ∧ D.reverse <+: strAt W h := by
    intro q hq1 hq hlt
    obtain ⟨h, hh, hsh, _, hpr⟩ := hoT q hq1 hq
    refine ⟨h, hh, ?_, hsh, hpr⟩
    rw [sAt_lt_iff T S hS1 hh hi, hsh, show sAt T S i = j + δ by rw [← hsdef]; omega]
    exact (shift _ _ hq1 hq hjo.1 hDpre).2.1 hlt

  set P : Prop := ∃ q, 1 ≤ q ∧ D <+: suffix T q ∧ suffix T q < suffix T j with hP
  have hSA : j = SA T (rangeBeg D T + 1) ↔ ¬ P := by
    have hsub : ((Finset.Icc 1 T.length).filter fun q => suffix T q < D) ⊆
        ((Finset.Icc 1 T.length).filter fun q => suffix T q < suffix T j) := by
      intro q hq; simp only [Finset.mem_filter] at hq ⊢
      exact ⟨hq.1, lt_of_lt_of_le hq.2 (prefix_le hDpre)⟩
    have hcard := Finset.card_le_card hsub
    have hISA : ISA T j = 1 + ((Finset.Icc 1 T.length).filter fun q => suffix T q < suffix T j).card :=
      rfl
    have hISAle := ISA_le T hjN
    have hrb : rangeBeg D T = ((Finset.Icc 1 T.length).filter fun q => suffix T q < D).card := rfl
    have step1 : j = SA T (rangeBeg D T + 1) ↔ ISA T j = rangeBeg D T + 1 := by
      constructor
      · intro e
        have hm : rangeBeg D T + 1 ∈ Finset.Icc 1 T.length := by simp; omega
        rw [e, ISA_SA T hm]
      · intro e; rw [← e, SA_ISA T hjN]
    rw [step1]
    constructor
    · rintro e ⟨q, hq1, hq, hlt⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hmem : q ∈ ((Finset.Icc 1 T.length).filter fun q => suffix T q < suffix T j) :=
        Finset.mem_filter.2 ⟨occN q hq1 hq, hlt⟩
      rw [← heq, Finset.mem_filter] at hmem
      exact absurd hmem.2 (not_lt.2 (prefix_le hq))
    · intro hnP
      have heq : ((Finset.Icc 1 T.length).filter fun q => suffix T q < D) =
          ((Finset.Icc 1 T.length).filter fun q => suffix T q < suffix T j) := by
        apply Finset.Subset.antisymm hsub
        intro q hq; simp only [Finset.mem_filter] at hq ⊢
        refine ⟨hq.1, ?_⟩
        by_contra hc
        exact hnP ⟨q, (Finset.mem_Icc.1 hq.1).1,
          prefix_of_le_of_le (not_lt.1 hc) hq.2.le hDpre, hq.2⟩
      rw [hISA, hrb, heq]; omega

  have hpsp : prefixSpecialPred W i (2 * τ + δ) =
      ((Finset.Icc 1 (i - 1)).filter fun h => (strAt W i).take (2 * τ + δ) <+: strAt W h).max :=
    rfl
  by_cases hPc : P
  · 
    refine ⟨fun e => absurd hPc (hSA.1 e), fun _ => ?_⟩
    obtain ⟨q, hq1, hq, hlt⟩ := hPc
    obtain ⟨h0, hh0, h0i, _, hpr0⟩ := occ_lt q hq1 hq hlt
    have hmemF : h0 ∈ (Finset.Icc 1 (i - 1)).filter
        (fun h => (strAt W i).take (2 * τ + δ) <+: strAt W h) := by
      rw [Finset.mem_filter, hX]; exact ⟨by simp at hh0 ⊢; omega, hpr0⟩
    obtain ⟨i', hi'⟩ := Finset.max_of_nonempty ⟨h0, hmemF⟩
    have hi'F := Finset.mem_of_max hi'
    rw [Finset.mem_filter, hX, Finset.mem_Icc] at hi'F
    have hi'k : i' ∈ Finset.Icc 1 S.card := by simp; omega
    have hi'i : i' < i := by omega
    obtain ⟨q'1, q'pre, q'lt, q'eq⟩ := lab_lt i' hi'k hi'F.2 hi'i
    set q' := sAt T S i' - δ
    have hprof : profile A W i (2 * τ + δ) = rangeMin A i' i := by
      unfold profile; rw [hpsp, hi']
    rw [hprof, hA, rangeMin_cappedLCE T S C hS1 hi'F.1.1 hi'i hik.2]
    set L := LCE T (sAt T S i') s with hL
    have hLq : LCE T q' j = δ + L := by
      rw [(shift _ _ q'1 q'pre hjo.1 hDpre).1, q'eq, hjδ]
    have hL2 : 2 * τ ≤ L := by
      have : 2 * τ + δ ≤ LCE T q' j := by
        rw [LCE_def, le_lcp_iff]
        refine ⟨?_, ?_, ?_⟩
        · have := q'pre.length_le; omega
        · have := hDpre.length_le; omega
        · rw [← hDlen, ← List.prefix_iff_eq_take.1 q'pre, ← List.prefix_iff_eq_take.1 hDpre]
      omega
    have hPLCP : PLCP T j = δ + L := by
      apply le_antisymm
      · rw [PLCP_eq T hjN]
        split_ifs with h1
        · omega
        · obtain ⟨hpm, hplt, _⟩ := phi_spec T hjN h1
          by_cases hlarge : 2 * τ + δ ≤ LCE T (phi T j) j
          · have hpp := pre_of_lce _ hlarge
            have hp1 := (Finset.mem_Icc.1 hpm).1
            obtain ⟨h, hh, hhi, hsh, hpr⟩ := occ_lt _ hp1 hpp hplt
            have hhF : h ∈ (Finset.Icc 1 (i - 1)).filter
                (fun h => (strAt W i).take (2 * τ + δ) <+: strAt W h) := by
              rw [Finset.mem_filter, hX]; exact ⟨by simp at hh ⊢; omega, hpr⟩
            have hhi' := Finset.le_max_of_eq hhF hi'
            rw [(shift _ _ hp1 hpp hjo.1 hDpre).1, ← hsh, hjδ]
            have := lcp_le_of_le_of_le (sAt_le_of_le T S hh hi'k hhi')
              (sAt_le_of_le T S hi'k hi hi'i.le)
            rw [← LCE_def, ← LCE_def] at this
            have e1 : LCE T (sAt T S h) s = LCE T (sAt T S h) (sAt T S i) := rfl
            have e2 : L = LCE T (sAt T S i') (sAt T S i) := rfl
            omega
          · omega
      · have := LCE_le_PLCP T hjN (occN q' q'1 q'pre) q'lt
        omega
    refine ⟨?_, ?_⟩
    · rw [hPLCP]; push_cast; omega
    · omega
  · 
    refine ⟨fun _ => ⟨?_, ?_⟩, fun e => absurd (hSA.2 hPc) e⟩
    · have hempty : ((Finset.Icc 1 (i - 1)).filter
          fun h => (strAt W i).take (2 * τ + δ) <+: strAt W h) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro h hh hpr
        rw [hX] at hpr
        have hh' : h ∈ Finset.Icc 1 S.card := by simp at hh ⊢; omega
        obtain ⟨a1, a2, a3, _⟩ := lab_lt h hh' hpr (by simp at hh; omega)
        exact hPc ⟨_, a1, a2, a3⟩
      unfold profile; rw [hpsp, hempty, Finset.max_empty]
    · rw [PLCP_eq T hjN]
      split_ifs with h1
      · omega
      · obtain ⟨hpm, hplt, _⟩ := phi_spec T hjN h1
        by_contra hc
        exact hPc ⟨_, (Finset.mem_Icc.1 hpm).1, pre_of_lce _ (by omega), hplt⟩

theorem lemma_9_12_full (T : List α) (τ : ℕ) (S : Finset ℕ) (C : ℕ) (hsync : IsSyncSet τ T S)
    (hC : 2 * τ ≤ C) :
    ((∀ i ∈ Finset.Icc 1 S.card, ∀ i' ∈ Finset.Icc 1 S.card, i ≠ i' →
        Disjoint (owned T τ S i) (owned T τ S i')) ∧
      (Finset.Icc 1 S.card).biUnion (fun i => owned T τ S i ∩ Finset.Icc 1 (T.length + 2 - 3 * τ)) =
        Finset.Icc 1 (T.length + 2 - 3 * τ) \ periodicPositions τ T) ∧
    ∀ i ∈ Finset.Icc 1 S.card, ∀ j ∈ owned T τ S i,
      (j = SA T (rangeBeg (factor T j (sAt T S i + 2 * τ)) T + 1) →
        profile (cappedLCE T S C) (labels T τ S) i (2 * τ + (sAt T S i - j)) = 0 ∧
        PLCP T j < 2 * τ + (sAt T S i - j)) ∧
      (j ≠ SA T (rangeBeg (factor T j (sAt T S i + 2 * τ)) T + 1) →
        ((profile (cappedLCE T S C) (labels T τ S) i (2 * τ + (sAt T S i - j)) : ℕ) : ℤ) =
          min (C : ℤ) ((PLCP T j : ℤ) - ((sAt T S i - j : ℕ) : ℤ)) ∧
        2 * τ ≤ profile (cappedLCE T S C) (labels T τ S) i (2 * τ + (sAt T S i - j))) := by
  have hS1 : S ⊆ Finset.Icc 1 (T.length + 1) := by
    intro x hx; have := Finset.mem_Icc.1 (hsync.2.2.2.1 hx); simp; omega
  exact ⟨⟨fun i hi i' hi' hne => owned_disjoint T τ S hS1 hi hi' hne, biUnion_owned T τ S hsync⟩,
    owned_profile T τ S C hsync hC⟩

end Part2

end CentralStrQ


set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CSQ7

open CentralStrQ CentralStrQ.Supplement ConstTimeISA.Main

section Gen
variable {α : Type} [LinearOrder α]

theorem lt_of_not_prefix : ∀ {P U V : List α}, P ≤ U → ¬ P <+: U → P <+: V → V < U
  | [], U, V, _, h, _ => absurd (List.nil_prefix) h
  | a :: P, [], V, h1, _, _ => absurd h1 (not_le.2 (List.nil_lt_cons _ _))
  | a :: P, b :: U, V, h1, h2, h3 => by
    obtain ⟨V', rfl⟩ : ∃ V', V = a :: V' := by
      obtain ⟨u, hu⟩ := h3; exact ⟨P ++ u, by rw [← hu]; rfl⟩
    rw [List.cons_prefix_cons] at h3
    rw [cons_le_cons'] at h1
    rcases h1 with h | ⟨rfl, h⟩
    · exact List.cons_lt_cons_iff.2 (Or.inl h)
    · have h2' : ¬ P <+: U := fun e => h2 (List.cons_prefix_cons.2 ⟨rfl, e⟩)
      exact List.cons_lt_cons_iff.2 (Or.inr ⟨rfl, lt_of_not_prefix h h2' h3.2⟩)

theorem not_lt_of_prefix {P U : List α} (h : P <+: U) : ¬ U < P := not_lt.2 (prefix_le h)

def occ (P T : List α) : Finset ℕ :=
  (Finset.Icc 1 T.length).filter fun j => j + P.length ≤ T.length + 1 ∧ factor T j (j + P.length) = P

theorem mem_occ {P T : List α} {j : ℕ} :
    j ∈ occ P T ↔ j ∈ Finset.Icc 1 T.length ∧ P <+: suffix T j := by
  unfold occ
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro hj
  simp only [Finset.mem_Icc] at hj
  rw [factor_eq_take, List.prefix_iff_eq_take]
  constructor
  · rintro ⟨_, h⟩; exact h.symm
  · intro h
    refine ⟨?_, h.symm⟩
    have := congrArg List.length h
    simp [suffix_length] at this; omega

theorem ISA_of_prefix (P T : List α) {j : ℕ} (hj : j ∈ occ P T) :
    ISA T j = 1 + rangeBeg P T +
      ((occ P T).filter fun y => suffix T y < suffix T j).card := by
  rw [ISA_eq]
  have hjP := (mem_occ.1 hj).2
  have e : ((Finset.Icc 1 T.length).filter fun p => suffix T p < suffix T j) =
      ((Finset.Icc 1 T.length).filter fun p => suffix T p < P) ∪
        ((occ P T).filter fun y => suffix T y < suffix T j) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_union, mem_occ]
    constructor
    · rintro ⟨hy, hlt⟩
      by_cases h1 : suffix T y < P
      · exact Or.inl ⟨hy, h1⟩
      · by_cases h2 : P <+: suffix T y
        · exact Or.inr ⟨⟨hy, h2⟩, hlt⟩
        · exact absurd (lt_of_not_prefix (not_lt.1 h1) h2 hjP) (not_lt.2 hlt.le)
    · rintro (⟨hy, h⟩ | ⟨⟨hy, _⟩, h⟩)
      · exact ⟨hy, lt_of_lt_of_le h (prefix_le hjP)⟩
      · exact ⟨hy, h⟩
  rw [e, Finset.card_union_of_disjoint]
  · unfold rangeBeg; omega
  · rw [Finset.disjoint_left]
    intro y h1 h2
    simp only [Finset.mem_filter, mem_occ] at h1 h2
    exact not_lt_of_prefix h2.1.2 h1.2

theorem ISA_mem_iff (P T : List α) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length) :
    j ∈ occ P T ↔ rangeBeg P T < ISA T j ∧ ISA T j ≤ rangeBeg P T + (occ P T).card := by
  constructor
  · intro h
    rw [ISA_of_prefix P T h]
    have : ((occ P T).filter fun y => suffix T y < suffix T j).card < (occ P T).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨j, h, by simp⟩
    omega
  · intro ⟨h1, h2⟩
    by_contra hn
    have hjP : ¬ P <+: suffix T j := fun e => hn (mem_occ.2 ⟨hj, e⟩)
    rw [ISA_eq] at h1 h2
    unfold rangeBeg at h1 h2
    by_cases hlt : suffix T j < P
    · 
      have hsub : ((Finset.Icc 1 T.length).filter fun p => suffix T p < suffix T j) ⊂
          ((Finset.Icc 1 T.length).filter fun p => suffix T p < P) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨j, by simp only [Finset.mem_filter]; exact ⟨hj, hlt⟩, by simp⟩
        · intro y hy; simp only [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.trans hlt⟩
      have := Finset.card_lt_card hsub; omega
    · have hsub : ((Finset.Icc 1 T.length).filter fun p => suffix T p < P) ∪ occ P T ⊆
          ((Finset.Icc 1 T.length).filter fun p => suffix T p < suffix T j) := by
        intro y hy
        simp only [Finset.mem_union, Finset.mem_filter, mem_occ] at hy ⊢
        rcases hy with ⟨hy, h⟩ | ⟨hy, h⟩
        · exact ⟨hy, lt_of_lt_of_le h (not_lt.1 hlt)⟩
        · exact ⟨hy, lt_of_not_prefix (not_lt.1 hlt) hjP h⟩
      have hd : Disjoint ((Finset.Icc 1 T.length).filter fun p => suffix T p < P) (occ P T) := by
        rw [Finset.disjoint_left]
        intro y h1 h2
        simp only [Finset.mem_filter] at h1
        exact not_lt_of_prefix (mem_occ.1 h2).2 h1.2
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd] at this
      omega

theorem SA_class (P T : List α) (H : Finset ℕ) (g : ℕ → ℕ) (hocc : occ P T = H.image g)
    (hmono : ∀ h ∈ H, ∀ h' ∈ H, h < h' → suffix T (g h) < suffix T (g h')) :
    (occ P T).card = H.card ∧
    ∀ h ∈ H, ISA T (g h) = 1 + rangeBeg P T + (H.filter (· < h)).card ∧
      SA T (rangeBeg P T + 1 + (H.filter (· < h)).card) = g h := by
  have hinj : Set.InjOn g H := by
    intro a ha b hb e
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd (congrArg (suffix T) e) (ne_of_lt (hmono a ha b hb h))
    · exact absurd (congrArg (suffix T) e) (ne_of_gt (hmono b hb a ha h))
  have hcard : (occ P T).card = H.card := by rw [hocc, Finset.card_image_of_injOn hinj]
  refine ⟨hcard, fun h hh => ?_⟩
  have hgocc : g h ∈ occ P T := by rw [hocc]; exact Finset.mem_image_of_mem g hh
  have hI : ISA T (g h) = 1 + rangeBeg P T + (H.filter (· < h)).card := by
    rw [ISA_of_prefix P T hgocc, hocc]
    have : ((H.image g).filter fun y => suffix T y < suffix T (g h)) =
        (H.filter (· < h)).image g := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hlt⟩
        refine ⟨a, ⟨ha, ?_⟩, rfl⟩
        by_contra hc
        rcases eq_or_lt_of_le (not_lt.1 hc) with e | e
        · subst e; exact lt_irrefl _ hlt
        · exact lt_asymm hlt (hmono h hh a ha e)
      · rintro ⟨a, ⟨ha, hlt⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, hmono a ha h hh hlt⟩
    rw [this, Finset.card_image_of_injOn (hinj.mono (by intro x hx; exact (Finset.mem_filter.1 hx).1))]
  refine ⟨hI, ?_⟩
  have hm : g h ∈ Finset.Icc 1 T.length := (mem_occ.1 hgocc).1
  rw [show rangeBeg P T + 1 + (H.filter (· < h)).card = ISA T (g h) by omega]
  exact SA_ISA T hm

end Gen

def cnt (P : ℕ → Prop) [DecidablePred P] (j : ℕ) : ℕ := ((Finset.Icc 1 j).filter P).card

theorem cnt_zero (P : ℕ → Prop) [DecidablePred P] : cnt P 0 = 0 := by
  simp [cnt]

theorem cnt_succ (P : ℕ → Prop) [DecidablePred P] (j : ℕ) :
    cnt P (j + 1) = cnt P j + if P (j + 1) then 1 else 0 := by
  unfold cnt
  have : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [this, Finset.filter_insert]
  have hn : j + 1 ∉ Finset.filter P (Finset.Icc 1 j) := by simp
  split_ifs with h
  · rw [Finset.card_insert_of_notMem hn]
  · simp

theorem cnt_mono (P : ℕ → Prop) [DecidablePred P] {i j : ℕ} (h : i ≤ j) : cnt P i ≤ cnt P j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact le_refl _
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with h' | h'
    · rw [h']
    · rw [cnt_succ]; have := ih (by omega); split_ifs <;> omega

theorem cnt_lt (P : ℕ → Prop) [DecidablePred P] {i j : ℕ} (hj : P j) (h : i < j) :
    cnt P i < cnt P j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [cnt_succ, if_pos hj]
  have := cnt_mono P (show i ≤ k by omega)
  omega

theorem cnt_pos (P : ℕ → Prop) [DecidablePred P] {j : ℕ} (hj : P j) (h1 : 1 ≤ j) :
    1 ≤ cnt P j := by
  have := cnt_lt P hj (show j - 1 < j by omega); omega

theorem filt_len (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    ((List.range' 1 n).filter (fun i => decide (P i))).length = cnt P n := by
  induction n with
  | zero => simp [cnt_zero]
  | succ n ih =>
    rw [List.range'_concat, List.filter_append, List.length_append, ih, cnt_succ]
    simp only [Nat.one_mul]
    rw [show 1 + n = n + 1 by omega]
    by_cases h : P (n + 1) <;> simp [h]

theorem filt_getD (P : ℕ → Prop) [DecidablePred P] (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (hP : P j) : ((List.range' 1 n).filter (fun i => decide (P i))).getD (cnt P j - 1) 0 = j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range'_concat, List.filter_append]
    simp only [Nat.one_mul]
    rw [show 1 + n = n + 1 by omega]
    rcases Nat.eq_or_lt_of_le hjn with h | h
    · subst h
      rw [List.getD_append_right _ _ _ _ (by rw [filt_len, cnt_succ, if_pos hP]; omega)]
      rw [filt_len, cnt_succ, if_pos hP]
      simp [hP]
    · rw [List.getD_append _ _ _ _ (by
        rw [filt_len]; have := cnt_pos P hP hj1; have := cnt_mono P (show j ≤ n by omega); omega)]
      exact ih (by omega)

theorem cnt_exists (P : ℕ → Prop) [DecidablePred P] (n r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ cnt P n) :
    ∃ j, 1 ≤ j ∧ j ≤ n ∧ P j ∧ cnt P j = r := by
  induction n with
  | zero => rw [cnt_zero] at h2; omega
  | succ n ih =>
    by_cases h : r ≤ cnt P n
    · obtain ⟨j, a, b, c, d⟩ := ih h; exact ⟨j, a, by omega, c, d⟩
    · rw [cnt_succ] at h2
      by_cases hp : P (n + 1)
      · refine ⟨n + 1, by omega, le_refl _, hp, ?_⟩
        rw [cnt_succ, if_pos hp] at *; omega
      · rw [if_neg hp] at h2; omega

theorem cnt_filter_lt (P : ℕ → Prop) [DecidablePred P] (n h : ℕ) (hh : h ∈ (Finset.Icc 1 n).filter P) :
    (((Finset.Icc 1 n).filter P).filter (· < h)).card = cnt P h - 1 := by
  simp only [Finset.mem_filter, Finset.mem_Icc] at hh
  have e : ((Finset.Icc 1 n).filter P).filter (· < h) = (Finset.Icc 1 (h - 1)).filter P := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1.1, by omega⟩, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨⟨h1.1, by omega⟩, h2⟩, by omega⟩
  rw [e]
  have := cnt_succ P (h - 1)
  rw [show h - 1 + 1 = h by omega, if_pos hh.2] at this
  unfold cnt at this ⊢; omega

section Pref
variable {β : Type} [DecidableEq β]

abbrev PP (W : List (List β)) (X : List β) (i : ℕ) : Prop := X <+: W.getD (i - 1) []

theorem prefixRank_eq (W : List (List β)) (j : ℕ) (X : List β) :
    prefixRank W j X = cnt (PP W X) j := rfl

theorem prefixSelect_eq_of (W : List (List β)) (X : List β) (j : ℕ) (hj1 : 1 ≤ j)
    (hjn : j ≤ W.length) (hP : PP W X j) : prefixSelect W (cnt (PP W X) j) X = j := by
  unfold prefixSelect
  rw [prefixRank_eq, if_pos ⟨cnt_pos _ hP hj1, cnt_mono _ hjn⟩]
  exact filt_getD (PP W X) W.length j hj1 hjn hP

theorem prefixSelect_spec (W : List (List β)) (X : List β) (r : ℕ) (h1 : 1 ≤ r)
    (h2 : r ≤ prefixRank W W.length X) :
    ∃ j, 1 ≤ j ∧ j ≤ W.length ∧ PP W X j ∧ cnt (PP W X) j = r ∧ prefixSelect W r X = j := by
  obtain ⟨j, a, b, c, d⟩ := cnt_exists (PP W X) W.length r h1 h2
  refine ⟨j, a, b, c, d, ?_⟩
  rw [← d]; exact prefixSelect_eq_of W X j a b c

theorem prefixSelect_zero (W : List (List β)) (X : List β) (r : ℕ)
    (h : ¬ (1 ≤ r ∧ r ≤ prefixRank W W.length X)) : prefixSelect W r X = 0 := by
  unfold prefixSelect; rw [if_neg h]

end Pref

end CSQ7


set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CSQ7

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

theorem map_add_lt (c : ℕ) : ∀ (U V : List ℕ), U < V → U.map (· + c) < V.map (· + c)
  | [], [], h => absurd h (lt_irrefl _)
  | _ :: _, [], h => absurd h (List.not_lt_nil _)
  | [], b :: V, _ => List.nil_lt_cons _ _
  | a :: U, b :: V, h => by
    simp only [List.map_cons]
    rcases List.cons_lt_cons_iff.1 h with h' | ⟨rfl, h'⟩
    · exact List.cons_lt_cons_iff.2 (Or.inl (by omega))
    · exact List.cons_lt_cons_iff.2 (Or.inr ⟨rfl, map_add_lt c U V h'⟩)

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

theorem drop_flatten_blocks {γ : ℕ} : ∀ (L : List (List ℕ)), (∀ b ∈ L, b.length = γ) →
    ∀ (i d : ℕ), i < L.length → d ≤ γ →
      L.flatten.drop (i * γ + d) = (L.getD i []).drop d ++ (L.drop (i + 1)).flatten
  | [], _, i, d, hi, _ => by simp at hi
  | b :: L, hL, 0, d, _, hd => by
    simp only [zero_mul, zero_add, List.flatten_cons, List.getD_cons_zero, List.drop_succ_cons,
      List.drop_zero]
    rw [List.drop_append_of_le_length (by rw [hL b (by simp)]; exact hd)]
  | b :: L, hL, i + 1, d, hi, hd => by
    simp only [List.flatten_cons, List.getD_cons_succ, List.drop_succ_cons]
    have hb : b.length = γ := hL b (by simp)
    rw [show (i + 1) * γ + d = b.length + (i * γ + d) by rw [hb]; ring, List.drop_append,
      List.drop_eq_nil_of_le (by omega), List.nil_append, show b.length + (i * γ + d) - b.length =
        i * γ + d by omega]
    exact drop_flatten_blocks L (fun x hx => hL x (by simp [hx])) i d (by simpa using hi) hd

section Seq
variable (σ : ℕ) (W : List (List ℕ))

def blk (i : ℕ) : List ℕ := (W.getD i []).reverse ++ [σ] ++ increase σ (mapSym W.length σ i)

theorem seqToStr_eq : seqToStr σ W = ((List.range W.length).map (blk σ W)).flatten := by
  unfold seqToStr blk; rfl

variable {σ W}
variable {m ℓ : ℕ}

theorem blk_length (hW : IsSeq σ m ℓ W) {i : ℕ} (hi : i < m) :
    (blk σ W i).length = ℓ + Nat.clog σ m + 1 := by
  obtain ⟨hm, hx⟩ := hW
  have : (W.getD i []).length = ℓ := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact (hx _ (List.getElem_mem _)).1
  unfold blk
  simp only [List.length_append, List.length_reverse, this, List.length_singleton, increase,
    List.length_map, mapSym, List.length_range, hm]
  ring

theorem seqToStr_length (hW : IsSeq σ m ℓ W) :
    (seqToStr σ W).length = m * (ℓ + Nat.clog σ m + 1) := by
  rw [seqToStr_eq, List.length_flatten]
  have hm := hW.1
  rw [List.map_map]
  have : ∀ x ∈ List.range W.length, (List.length ∘ blk σ W) x = ℓ + Nat.clog σ m + 1 := by
    intro x hx; simp only [Function.comp_apply]; rw [blk_length hW (by simp at hx; omega)]
  rw [List.map_congr_left this]; simp [hm]

theorem suffix_seqToStr (hW : IsSeq σ m ℓ W) {i d : ℕ} (hi : i < m) (hd : d ≤ ℓ + Nat.clog σ m + 1) :
    ∃ R, suffix (seqToStr σ W) (i * (ℓ + Nat.clog σ m + 1) + d + 1) = (blk σ W i).drop d ++ R := by
  have hm := hW.1
  refine ⟨(((List.range W.length).map (blk σ W)).drop (i + 1)).flatten, ?_⟩
  unfold suffix
  rw [seqToStr_eq, show i * (ℓ + Nat.clog σ m + 1) + d + 1 - 1 = i * (ℓ + Nat.clog σ m + 1) + d by omega,
    drop_flatten_blocks _ _ i d (by simp; omega) hd]
  · congr 2
    rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp
  · intro b hb
    simp only [List.mem_map, List.mem_range] at hb
    obtain ⟨x, hx, rfl⟩ := hb
    exact blk_length hW (by rw [hW.1] at hx; exact hx)

theorem prefix_sep : ∀ (A B R : List ℕ) (c : ℕ), (∀ a ∈ A, a < σ) → (∀ b ∈ B, b < σ) → σ ≤ c →
    A ++ [σ] <+: B ++ c :: R → A = B
  | [], [], R, c, _, _, _, _ => rfl
  | [], b :: B, R, c, _, hB, _, h => by
    rw [List.nil_append, List.cons_append, List.cons_prefix_cons] at h
    have := h.1
    have := hB b (by simp); omega
  | a :: A, [], R, c, hA, _, hc, h => by
    rw [List.cons_append, List.nil_append, List.cons_prefix_cons] at h
    have := h.1
    have := hA a (by simp); omega
  | a :: A, b :: B, R, c, hA, hB, hc, h => by
    rw [List.cons_append, List.cons_append, List.cons_prefix_cons] at h
    rw [h.1, prefix_sep A B R c (fun x hx => hA x (by simp [hx])) (fun x hx => hB x (by simp [hx]))
      hc h.2]

theorem getD_isStr (hW : IsSeq σ m ℓ W) {i : ℕ} (hi : i < m) :
    (W.getD i []).length = ℓ ∧ IsStr σ (W.getD i []) := by
  rw [List.getD_eq_getElem _ _ (by rw [hW.1]; exact hi)]
  exact hW.2 _ (List.getElem_mem _)

theorem decomp {j m γ : ℕ} (hγ : 0 < γ) (h1 : 1 ≤ j) (h2 : j ≤ m * γ) :
    ∃ i d, i < m ∧ d < γ ∧ j = i * γ + d + 1 := by
  refine ⟨(j - 1) / γ, (j - 1) % γ, ?_, Nat.mod_lt _ hγ, ?_⟩
  · by_contra hc
    have : m * γ ≤ (j - 1) / γ * γ := Nat.mul_le_mul_right _ (by omega)
    have := Nat.div_mul_le_self (j - 1) γ
    omega
  · have := Nat.div_add_mod' (j - 1) γ; omega

theorem pos_suffix (hW : IsSeq σ m ℓ W) {X : List ℕ} (hXℓ : X.length ≤ ℓ) {h : ℕ} (h1 : 1 ≤ h)
    (h2 : h ≤ m) (hpre : PP W X h) :
    (ℓ + Nat.clog σ m + 1) * h - (Nat.clog σ m + X.length) ∈ Finset.Icc 1 (seqToStr σ W).length ∧
    ∃ R, suffix (seqToStr σ W) ((ℓ + Nat.clog σ m + 1) * h - (Nat.clog σ m + X.length)) =
        X.reverse ++ [σ] ++ increase σ (mapSym m σ (h - 1)) ++ R := by
  have hi : h - 1 < m := by omega
  obtain ⟨hWl, hWs⟩ := getD_isStr hW hi
  have hXeq : X = (W.getD (h - 1) []).take X.length := List.prefix_iff_eq_take.1 hpre
  have hpos : (ℓ + Nat.clog σ m + 1) * h - (Nat.clog σ m + X.length) =
      (h - 1) * (ℓ + Nat.clog σ m + 1) + (ℓ - X.length) + 1 := by
    have : (ℓ + Nat.clog σ m + 1) * h = (h - 1) * (ℓ + Nat.clog σ m + 1) + (ℓ + Nat.clog σ m + 1) := by
      rw [mul_comm]; conv_lhs => rw [show h = (h - 1) + 1 by omega]
      ring
    omega
  refine ⟨?_, ?_⟩
  · simp only [Finset.mem_Icc]; rw [seqToStr_length hW, hpos]
    constructor; · omega
    have : (h - 1) * (ℓ + Nat.clog σ m + 1) + (ℓ + Nat.clog σ m + 1) ≤ m * (ℓ + Nat.clog σ m + 1) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  · obtain ⟨R, hR⟩ := suffix_seqToStr hW hi (d := ℓ - X.length) (by omega)
    refine ⟨R, ?_⟩
    rw [hpos, hR]
    unfold blk
    rw [List.append_assoc, List.drop_append_of_le_length (by simp only [List.length_append, List.length_reverse, hWl, List.length_singleton]; omega),
      List.drop_reverse, hWl, show ℓ - (ℓ - X.length) = X.length by omega, ← hXeq, hW.1]
    simp

theorem occ_seq (hσ : 2 ≤ σ) (hW : IsSeq σ m ℓ W) {X : List ℕ} (hX : IsStr σ X) (hXne : X ≠ [])
    (hXℓ : X.length ≤ ℓ) :
    occ (X.reverse ++ [σ]) (seqToStr σ W) =
      ((Finset.Icc 1 m).filter (PP W X)).image
        (fun h => (ℓ + Nat.clog σ m + 1) * h - (Nat.clog σ m + X.length)) := by
  ext j
  rw [mem_occ, Finset.mem_image]
  constructor
  · rintro ⟨hj, hP⟩
    simp only [Finset.mem_Icc] at hj
    rw [seqToStr_length hW] at hj
    obtain ⟨i, d, hi, hd, hjd⟩ := decomp (by omega) hj.1 hj.2
    obtain ⟨R, hR⟩ := suffix_seqToStr hW hi (d := d) (by omega)
    rw [hjd, hR] at hP
    obtain ⟨hWl, hWs⟩ := getD_isStr hW hi
    have hWl' : (W[i]?.getD []).length = ℓ := by rw [← List.getD_eq_getElem?_getD]; exact hWl
    have hXr : ∀ a ∈ X.reverse, a < σ := fun a ha => hX a (List.mem_reverse.1 ha)
    by_cases hdl : d ≤ ℓ
    · have e : (blk σ W i).drop d ++ R =
          (W.getD i []).reverse.drop d ++ σ :: (increase σ (mapSym W.length σ i) ++ R) := by
        unfold blk
        rw [List.append_assoc, List.drop_append_of_le_length (by simp only [List.length_append, List.length_reverse, hWl, List.length_singleton]; omega)]
        simp
      rw [e] at hP
      have hA := prefix_sep X.reverse ((W.getD i []).reverse.drop d) _ σ hXr
        (fun b hb => hWs b (List.mem_reverse.1 (List.mem_of_mem_drop hb))) le_rfl hP
      have hlx : X.length = ℓ - d := by
        have := congrArg List.length hA; simp [hWl, hWl'] at this; omega
      rw [List.drop_reverse, hWl] at hA
      have hX' : X = (W.getD i []).take (ℓ - d) := by
        have := congrArg List.reverse hA; simpa using this
      refine ⟨i + 1, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        show X <+: W.getD (i + 1 - 1) []
        rw [show i + 1 - 1 = i by omega, hX']; exact List.take_prefix _ _
      · rw [hjd, hlx]
        have : (ℓ + Nat.clog σ m + 1) * (i + 1) = i * (ℓ + Nat.clog σ m + 1) + (ℓ + Nat.clog σ m + 1) := by
          ring
        omega
    · exfalso
      have e : (blk σ W i).drop d =
          (increase σ (mapSym W.length σ i)).drop (d - (ℓ + 1)) := by
        unfold blk
        rw [List.drop_append, List.drop_eq_nil_of_le (by simp only [List.length_append, List.length_reverse, hWl, List.length_singleton]; omega)]
        simp [hWl, hWl']
      have hne : (increase σ (mapSym W.length σ i)).drop (d - (ℓ + 1)) ≠ [] := by
        simp [increase, mapSym, hW.1]; omega
      obtain ⟨y, Y, hy⟩ := List.exists_cons_of_ne_nil hne
      have hymem : y ∈ increase σ (mapSym W.length σ i) :=
        List.mem_of_mem_drop (by rw [hy]; simp)
      have hyσ : σ ≤ y := by
        simp only [increase, List.mem_map] at hymem; obtain ⟨a, _, rfl⟩ := hymem; omega
      rw [e, hy] at hP
      obtain ⟨z, Z, hz⟩ := List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.2 hXne)
      rw [hz, List.cons_append, List.cons_append, List.cons_prefix_cons] at hP
      have := hP.1
      have := hXr z (by rw [hz]; simp)
      omega
  · rintro ⟨h, hh, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Icc] at hh
    obtain ⟨hm, R, hR⟩ := pos_suffix hW hXℓ hh.1.1 hh.1.2 hh.2
    refine ⟨hm, ?_⟩
    rw [hR, List.append_assoc]; exact List.prefix_append _ _

theorem occ_seq_mono (hσ : 2 ≤ σ) (hσm : σ ≤ m) (hW : IsSeq σ m ℓ W) {X : List ℕ}
    (hXℓ : X.length ≤ ℓ) {h h' : ℕ} (hh : h ∈ (Finset.Icc 1 m).filter (PP W X))
    (hh' : h' ∈ (Finset.Icc 1 m).filter (PP W X)) (hlt : h < h') :
    suffix (seqToStr σ W) ((ℓ + Nat.clog σ m + 1) * h - (Nat.clog σ m + X.length)) <
      suffix (seqToStr σ W) ((ℓ + Nat.clog σ m + 1) * h' - (Nat.clog σ m + X.length)) := by
  simp only [Finset.mem_filter, Finset.mem_Icc] at hh hh'
  obtain ⟨_, R, hR⟩ := pos_suffix hW hXℓ hh.1.1 hh.1.2 hh.2
  obtain ⟨_, R', hR'⟩ := pos_suffix hW hXℓ hh'.1.1 hh'.1.2 hh'.2
  rw [hR, hR']
  simp only [List.append_assoc]
  rw [app_left_lt_iff, app_left_lt_iff]
  apply app_lt_app_of_len
  · simp [increase, mapSym]
  · apply map_add_lt
    have := dig_lt σ (by omega) (Nat.clog σ m) (h - 1) (h' - 1) (by omega)
      (by have := Nat.le_pow_clog (show 1 < σ by omega) m; omega)
    simpa [dig, mapSym] using this

theorem lemma_4_26' (hσ : 2 ≤ σ) (hσm : σ ≤ m) (hW : IsSeq σ m ℓ W) {X : List ℕ}
    (hX : IsStr σ X) (hXne : X ≠ []) (hXℓ : X.length ≤ ℓ) :
    (occ (X.reverse ++ [σ]) (seqToStr σ W)).card = prefixRank W m X ∧
    (∀ h ∈ (Finset.Icc 1 m).filter (PP W X),
      ISA (seqToStr σ W) ((ℓ + Nat.clog σ m + 1) * h - (Nat.clog σ m + X.length)) =
        rangeBeg (X.reverse ++ [σ]) (seqToStr σ W) + cnt (PP W X) h) ∧
    ∀ r, 1 ≤ r → r ≤ prefixRank W m X →
      SA (seqToStr σ W) (rangeBeg (X.reverse ++ [σ]) (seqToStr σ W) + r) =
        (ℓ + Nat.clog σ m + 1) * prefixSelect W r X - (Nat.clog σ m + X.length) := by
  obtain ⟨hc, hall⟩ := SA_class _ _ _ _ (occ_seq hσ hW hX hXne hXℓ)
    (fun h hh h' hh' hlt => occ_seq_mono hσ hσm hW hXℓ hh hh' hlt)
  have hcard : ((Finset.Icc 1 m).filter (PP W X)).card = prefixRank W m X := rfl
  refine ⟨by rw [hc, hcard], ?_, ?_⟩
  · intro h hh
    have := (hall h hh).1
    rw [cnt_filter_lt _ _ _ hh] at this
    have := cnt_pos (PP W X) (Finset.mem_filter.1 hh).2 (Finset.mem_Icc.1 (Finset.mem_filter.1 hh).1).1
    omega
  · intro r hr1 hr2
    have hm := hW.1
    obtain ⟨j, hj1, hjn, hjP, hjc, hsel⟩ := prefixSelect_spec W X r hr1 (by rw [hm]; exact hr2)
    have hjH : j ∈ (Finset.Icc 1 m).filter (PP W X) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hj1, by omega⟩, hjP⟩
    have := (hall j hjH).2
    rw [cnt_filter_lt _ _ _ hjH, hjc, show rangeBeg (X.reverse ++ [σ]) (seqToStr σ W) + 1 + (r - 1) =
      rangeBeg (X.reverse ++ [σ]) (seqToStr σ W) + r by omega] at this
    rw [hsel, this]

end Seq

end CSQ7


set_option autoImplicit false

namespace CSQ7

open CentralStrQ CentralStrQ.Supplement ConstTimeISA.Main

theorem getD_of_suffix {T : List ℕ} {p x : ℕ} {R : List ℕ} (h : suffix T p = x :: R) (hp : 1 ≤ p) :
    T.getD (p - 1) 0 = x := by
  unfold suffix at h
  have hlt : p - 1 < T.length := by
    by_contra hc; rw [List.drop_eq_nil_of_le (by omega)] at h; simp at h
  rw [List.drop_eq_getElem_cons hlt] at h
  rw [List.getD_eq_getElem _ _ hlt]; exact (List.cons.inj h).1

theorem occCard_eq (P T : List ℕ) :
    ((Finset.Icc 1 T.length).filter fun j => j + P.length ≤ T.length + 1 ∧
      factor T j (j + P.length) = P).card = (occ P T).card := rfl

theorem prefixSelectOpt_of (W : List (List ℕ)) (X : List ℕ) (r : ℕ) (h1 : 1 ≤ r)
    (h2 : r ≤ prefixRank W W.length X) :
    ∃ j, 1 ≤ j ∧ j ≤ W.length ∧ PP W X j ∧ cnt (PP W X) j = r ∧ prefixSelect W r X = j ∧
      prefixSelectOpt W r X = some j := by
  obtain ⟨j, a, b, c, d, e⟩ := prefixSelect_spec W X r h1 h2
  refine ⟨j, a, b, c, d, e, ?_⟩
  unfold prefixSelectOpt; rw [e, if_neg (by omega)]

theorem prefixSelectOpt_none (W : List (List ℕ)) (X : List ℕ) (r : ℕ)
    (h : prefixRank W W.length X < r) : prefixSelectOpt W r X = none := by
  unfold prefixSelectOpt; rw [prefixSelect_zero W X r (by omega), if_pos rfl]

section
variable {σ m ℓ : ℕ} {W : List (List ℕ)}

theorem ext_take (hW : IsSeq σ m ℓ W) {X : List ℕ} (hXℓ : X.length < ℓ) {j : ℕ} (hj1 : 1 ≤ j)
    (hjm : j ≤ m) (hP : PP W X j) :
    (W.getD (j - 1) []).take (X.length + 1) = X ++ [(W.getD (j - 1) [])[X.length]'(by
      rw [(getD_isStr hW (by omega)).1]; exact hXℓ)] ∧
    (W.getD (j - 1) [])[X.length]'(by rw [(getD_isStr hW (by omega)).1]; exact hXℓ) < σ := by
  have hl := (getD_isStr hW (show j - 1 < m by omega)).1
  refine ⟨?_, (getD_isStr hW (show j - 1 < m by omega)).2 _ (List.getElem_mem _)⟩
  rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
  simp only [Option.toList_some]
  congr 1
  exact (List.prefix_iff_eq_take.1 hP).symm

end

theorem lemma_7_1 (σ m ℓ : ℕ) (hσ : 2 ≤ σ) (hσm : σ ≤ m) (hℓ : 1 ≤ ℓ) (W : List (List ℕ))
    (hW : IsSeq σ m ℓ W) (X : List ℕ) (hX : IsStr σ X) (hXne : X ≠ []) (hXℓ : X.length < ℓ)
    (r : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) :
    let T := seqToStr σ W
    let c := σ
    let P := X.reverse ++ [c]
    let bX := rangeBeg P T
    let eX := rangeBeg P T + ((Finset.Icc 1 T.length).filter fun j =>
      j + P.length ≤ T.length + 1 ∧ factor T j (j + P.length) = P).card
    prefixExtAccess W r X = if bX + r ≤ eX then some (BWT (seqToStr σ W) (bX + r)) else none := by
  intro T c P bX eX
  obtain ⟨hcard, hISA, hSA⟩ := lemma_4_26' hσ hσm hW hX hXne hXℓ.le
  have heX : eX = bX + prefixRank W m X := by
    show rangeBeg P T + _ = _; rw [occCard_eq, hcard]
  have hm := hW.1
  by_cases hrt : r ≤ prefixRank W m X
  · rw [if_pos (by omega)]
    obtain ⟨j, hj1, hjn, hjP, hjc, hsel, hopt⟩ := prefixSelectOpt_of W X r hr (by rw [hm]; exact hrt)
    unfold prefixExtAccess; rw [hopt]
    simp only
    obtain ⟨htake, -⟩ := ext_take hW hXℓ hj1 (by omega) hjP
    set d := (W.getD (j - 1) [])[X.length]'(by rw [(getD_isStr hW (by omega)).1]; exact hXℓ)
    rw [List.getElem?_eq_getElem (by rw [(getD_isStr hW (by omega)).1]; exact hXℓ)]
    congr 1

    have hX' : (X ++ [d]).length ≤ ℓ := by simp; omega
    have hP' : PP W (X ++ [d]) j := by show _ <+: _; rw [← htake]; exact List.take_prefix _ _
    obtain ⟨hmem, R, hR⟩ := pos_suffix hW hX' hj1 (by omega) hP'
    have hq := hSA r hr hrt
    rw [hsel] at hq
    unfold BWT
    have hpos : (ℓ + Nat.clog σ m + 1) * j - (Nat.clog σ m + (X ++ [d]).length) + 1 =
        (ℓ + Nat.clog σ m + 1) * j - (Nat.clog σ m + X.length) := by
      simp only [List.length_append, List.length_singleton]
      have : (ℓ + Nat.clog σ m + 1) * j ≥ (ℓ + Nat.clog σ m + 1) * 1 := Nat.mul_le_mul_left _ hj1
      omega
    have hmem' := Finset.mem_Icc.1 hmem
    rw [show bX + r = rangeBeg (X.reverse ++ [σ]) (seqToStr σ W) + r from rfl, hq,
      if_pos (by omega), ← hpos, show (ℓ + Nat.clog σ m + 1) * j - (Nat.clog σ m + (X ++ [d]).length) + 1 - 2 =
        (ℓ + Nat.clog σ m + 1) * j - (Nat.clog σ m + (X ++ [d]).length) - 1 by omega]
    symm
    apply getD_of_suffix (R := X.reverse ++ [σ] ++ increase σ (mapSym m σ (j - 1)) ++ R) _ hmem'.1
    rw [hR]; simp [d]
  · rw [if_neg (by omega)]
    unfold prefixExtAccess
    rw [prefixSelectOpt_none W X r (by rw [hm]; omega)]

theorem lemma_7_23 (σ m ℓ : ℕ) (hσ : 2 ≤ σ) (hσm : σ ≤ m) (hℓ : 1 ≤ ℓ) (W : List (List ℕ))
    (hW : IsSeq σ m ℓ W) (X : List ℕ) (hX : IsStr σ X) (hXne : X ≠ []) (hXℓ : X.length < ℓ)
    (r : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) :
    let T := seqToStr σ W
    let c := σ
    let rangeEnd : List ℕ → ℕ := fun P => rangeBeg P T + ((Finset.Icc 1 T.length).filter fun j =>
      j + P.length ≤ T.length + 1 ∧ factor T j (j + P.length) = P).card
    let bX := rangeBeg (X.reverse ++ [c]) T
    let eX := rangeEnd (X.reverse ++ [c])
    (eX < bX + r → prefixExtMap W r X = none) ∧
    (bX + r ≤ eX →
      (∃! a : ℕ, a < σ ∧ rangeBeg [a] T < LF T (bX + r) ∧ LF T (bX + r) ≤ rangeEnd [a]) ∧
      ∀ a : ℕ, a < σ → rangeBeg [a] T < LF T (bX + r) → LF T (bX + r) ≤ rangeEnd [a] →
        ∃ s : ℕ, prefixExtMap W r X = some (a, s) ∧
          (s : ℤ) = (LF T (bX + r) : ℤ) - rangeBeg ((X ++ [a]).reverse ++ [c]) T) := by
  intro T c rangeEnd bX eX
  obtain ⟨hcard, hISA, hSA⟩ := lemma_4_26' hσ hσm hW hX hXne hXℓ.le
  have hRE : ∀ P, rangeEnd P = rangeBeg P T + (occ P T).card := fun P => rfl
  have heX : eX = bX + prefixRank W m X := by
    show rangeEnd _ = _; rw [hRE, hcard]
  have hm := hW.1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold prefixExtMap
    rw [prefixSelectOpt_none W X r (by rw [hm]; omega)]
  have hrt : r ≤ prefixRank W m X := by omega
  obtain ⟨j, hj1, hjn, hjP, hjc, hsel, hopt⟩ := prefixSelectOpt_of W X r hr (by rw [hm]; exact hrt)
  obtain ⟨htake, hdσ⟩ := ext_take hW hXℓ hj1 (by omega) hjP
  set d := (W.getD (j - 1) [])[X.length]'(by rw [(getD_isStr hW (by omega)).1]; exact hXℓ)
  have hX' : (X ++ [d]).length ≤ ℓ := by simp; omega
  have hP' : PP W (X ++ [d]) j := by show _ <+: _; rw [← htake]; exact List.take_prefix _ _
  have hXd : IsStr σ (X ++ [d]) := by
    intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl; exacts [hX x hx, hdσ]
  obtain ⟨_, hISA', _⟩ := lemma_4_26' hσ hσm hW hXd (by simp) hX'
  have hjH' : j ∈ (Finset.Icc 1 m).filter (PP W (X ++ [d])) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hj1, by omega⟩, hP'⟩
  have hI := hISA' j hjH'
  obtain ⟨hmem, R, hR⟩ := pos_suffix hW hX' hj1 (by omega) hP'
  have hmem' := Finset.mem_Icc.1 hmem
  have hq := hSA r hr hrt
  rw [hsel] at hq
  have hpos : (ℓ + Nat.clog σ m + 1) * j - (Nat.clog σ m + (X ++ [d]).length) + 1 =
      (ℓ + Nat.clog σ m + 1) * j - (Nat.clog σ m + X.length) := by
    simp only [List.length_append, List.length_singleton]
    have : (ℓ + Nat.clog σ m + 1) * j ≥ (ℓ + Nat.clog σ m + 1) * 1 := Nat.mul_le_mul_left _ hj1
    omega
  set p' := (ℓ + Nat.clog σ m + 1) * j - (Nat.clog σ m + (X ++ [d]).length) with hp'

  have hLF : LF T (bX + r) = ISA T p' := by
    unfold LF
    rw [show bX + r = rangeBeg (X.reverse ++ [σ]) (seqToStr σ W) + r from rfl, hq, ← hpos,
      if_pos (by omega), Nat.add_sub_cancel]
  have hsp : prefixSpecialRank W j (X.length + 1) = cnt (PP W (X ++ [d])) j := by
    unfold prefixSpecialRank; rw [htake]; rfl
  have hsuf : [d] <+: suffix T p' := by
    show [d] <+: suffix (seqToStr σ W) p'
    rw [hR]; simp
  have hp'mem : p' ∈ Finset.Icc 1 T.length := hmem
  have hocc : p' ∈ occ [d] T := mem_occ.2 ⟨hp'mem, hsuf⟩
  have hint := (ISA_mem_iff [d] T hp'mem).1 hocc
  refine ⟨⟨d, ⟨hdσ, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [hLF]; exact hint.1
  · rw [hLF, hRE]; exact hint.2
  · rintro a' ⟨-, h1, h2⟩
    rw [hLF] at h1; rw [hLF, hRE] at h2
    have := mem_occ.1 ((ISA_mem_iff [a'] T hp'mem).2 ⟨h1, h2⟩)
    have h3 := this.2
    rw [show suffix T p' = d :: (X.reverse ++ [σ] ++ increase σ (mapSym m σ (j - 1)) ++ R) by
      show suffix (seqToStr σ W) p' = _; rw [hR]; simp] at h3
    simpa using h3
  · intro a ha h1 h2
    have had : a = d := by
      rw [hLF] at h1; rw [hLF, hRE] at h2
      have h3 := (mem_occ.1 ((ISA_mem_iff [a] T hp'mem).2 ⟨h1, h2⟩)).2
      rw [show suffix T p' = d :: (X.reverse ++ [σ] ++ increase σ (mapSym m σ (j - 1)) ++ R) by
        show suffix (seqToStr σ W) p' = _; rw [hR]; simp] at h3
      simpa using h3
    subst had
    refine ⟨cnt (PP W (X ++ [d])) j, ?_, ?_⟩
    · unfold prefixExtMap; rw [hopt]
      simp only
      rw [List.getElem?_eq_getElem (by rw [(getD_isStr hW (by omega)).1]; exact hXℓ), hsp]
      rfl
    · rw [hLF]; show _ = ((ISA (seqToStr σ W) p' : ℕ) : ℤ) - _
      have e : rangeBeg ((X ++ [d]).reverse ++ [c]) T =
          rangeBeg ((X ++ [d]).reverse ++ [σ]) (seqToStr σ W) := rfl
      rw [hI, e]; push_cast; ring

theorem lemma_7_32 (σ m ℓ : ℕ) (hσ : 2 ≤ σ) (hσm : σ ≤ m) (hℓ : 1 ≤ ℓ) (W : List (List ℕ))
    (hW : IsSeq σ m ℓ W) (X : List ℕ) (hX : IsStr σ X) (hX2 : 2 ≤ X.length) (hXℓ : X.length ≤ ℓ)
    (r : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) :
    let T := seqToStr σ W
    let c := σ
    let Y := X.dropLast
    let bX := rangeBeg (X.reverse ++ [c]) T
    let eX := rangeBeg (X.reverse ++ [c]) T + ((Finset.Icc 1 T.length).filter fun j =>
      j + (X.reverse ++ [c]).length ≤ T.length + 1 ∧
        factor T j (j + (X.reverse ++ [c]).length) = X.reverse ++ [c]).card
    let bY := rangeBeg (Y.reverse ++ [c]) T
    (prefixContrMap W r X).map (fun s => (s : ℤ)) =
      if bX + r ≤ eX then some ((LFinv T (bX + r) : ℤ) - bY) else none := by
  intro T c Y bX eX bY
  have hXne : X ≠ [] := by intro h; rw [h] at hX2; simp at hX2
  obtain ⟨hcard, hISA, hSA⟩ := lemma_4_26' hσ hσm hW hX hXne hXℓ
  have heX : eX = bX + prefixRank W m X := by
    show rangeBeg _ T + _ = _; rw [occCard_eq, hcard]
  have hm := hW.1
  by_cases hrt : r ≤ prefixRank W m X
  · rw [if_pos (by omega)]
    obtain ⟨j, hj1, hjn, hjP, hjc, hsel, hopt⟩ := prefixSelectOpt_of W X r hr (by rw [hm]; exact hrt)
    have hYX : Y <+: X := List.dropLast_prefix X
    have hYl : Y.length = X.length - 1 := by simp [Y]
    have hYP : PP W Y j := hYX.trans hjP
    have hYne : Y ≠ [] := by intro h; rw [h] at hYl; simp at hYl; omega
    have hYs : IsStr σ Y := fun x hx => hX x (hYX.subset hx)
    obtain ⟨_, hISAY, _⟩ := lemma_4_26' hσ hσm hW hYs hYne (by omega)
    have hjH : j ∈ (Finset.Icc 1 m).filter (PP W Y) := by
      simp only [Finset.mem_Icc, Finset.mem_filter]; exact ⟨⟨hj1, by omega⟩, hYP⟩
    have hI := hISAY j hjH
    obtain ⟨hmem, R, hR⟩ := pos_suffix hW (show Y.length ≤ ℓ by omega) hj1 (by omega) hYP
    have hmem' := Finset.mem_Icc.1 hmem
    have hq := hSA r hr hrt
    rw [hsel] at hq
    have hpos : (ℓ + Nat.clog σ m + 1) * j - (Nat.clog σ m + X.length) + 1 =
        (ℓ + Nat.clog σ m + 1) * j - (Nat.clog σ m + Y.length) := by
      have : (ℓ + Nat.clog σ m + 1) * j ≥ (ℓ + Nat.clog σ m + 1) * 1 := Nat.mul_le_mul_left _ hj1
      omega
    have hTl : (seqToStr σ W).length = m * (ℓ + Nat.clog σ m + 1) := seqToStr_length hW
    have hlt : (ℓ + Nat.clog σ m + 1) * j - (Nat.clog σ m + X.length) < T.length := by
      show _ < (seqToStr σ W).length
      rw [hTl]
      have : (ℓ + Nat.clog σ m + 1) * j ≤ (ℓ + Nat.clog σ m + 1) * m := Nat.mul_le_mul_left _ (by omega)
      rw [mul_comm m]; omega
    have hLFi : LFinv T (bX + r) = ISA T ((ℓ + Nat.clog σ m + 1) * j - (Nat.clog σ m + Y.length)) := by
      unfold LFinv
      rw [show bX + r = rangeBeg (X.reverse ++ [σ]) (seqToStr σ W) + r from rfl, hq, if_pos hlt, hpos]
    have hsp : prefixSpecialRank W j (X.length - 1) = cnt (PP W Y) j := by
      unfold prefixSpecialRank
      have : (W.getD (j - 1) []).take (X.length - 1) = Y := by
        rw [← hYl]; exact (List.prefix_iff_eq_take.1 hYP).symm
      rw [this]; rfl
    unfold prefixContrMap; rw [hopt]
    simp only [Option.map_some, Option.some.injEq]
    rw [hsp, hLFi]
    have e2 : ISA T ((ℓ + Nat.clog σ m + 1) * j - (Nat.clog σ m + Y.length)) =
        rangeBeg (Y.reverse ++ [σ]) (seqToStr σ W) + cnt (PP W Y) j := hI
    have e3 : bY = rangeBeg (Y.reverse ++ [σ]) (seqToStr σ W) := rfl
    rw [e2, e3]; push_cast; ring_nf
    rfl
  · rw [if_neg (by omega)]
    unfold prefixContrMap
    rw [prefixSelectOpt_none W X r (by rw [hm]; omega)]; rfl

theorem max_eq_of (s : Finset ℕ) (a : ℕ) (h : a ∈ s) (h2 : ∀ b ∈ s, b ≤ a) :
    s.max = (a : WithBot ℕ) :=
  le_antisymm (Finset.max_le (fun b hb => WithBot.coe_le_coe.2 (h2 b hb))) (Finset.le_max h)

theorem pred_some (W : List (List ℕ)) {i p i'' : ℕ} (hp : p ≤ (strAt W i).length)
    (hpre : PP W ((strAt W i).take p) i'')
    (h1 : 1 ≤ i'') (hlt : i'' < i)
    (hgap : ∀ h, i'' < h → h < i → ¬ PP W ((strAt W i).take p) h) :
    prefixSpecialPred W i p = (i'' : WithBot ℕ) ∧
      (strAt W i'').take p = (strAt W i).take p := by
  refine ⟨?_, ?_⟩
  · unfold prefixSpecialPred prefixPred
    apply max_eq_of
    · simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨h1, by omega⟩, hpre⟩
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_Icc] at hb
      by_contra hc
      exact hgap b (by omega) (by omega) hb.2
  · have e := List.prefix_iff_eq_take.1 hpre
    have hlen : ((strAt W i).take p).length = p := by rw [List.length_take]; omega
    rw [hlen] at e; exact e.symm

theorem pred_none (W : List (List ℕ)) {i p : ℕ}
    (hnone : ∀ h, 1 ≤ h → h < i → ¬ PP W ((strAt W i).take p) h) (i' : ℕ) (hi' : 1 ≤ i') :
    prefixSpecialPred W i p = ⊥ ∧
      ¬ (i' < i ∧ (strAt W i').take p = (strAt W i).take p) := by
  refine ⟨?_, ?_⟩
  · unfold prefixSpecialPred prefixPred
    apply Finset.max_eq_bot.2
    apply Finset.filter_eq_empty_iff.2
    intro h hh; simp only [Finset.mem_Icc] at hh
    exact hnone h hh.1 (by omega)
  · rintro ⟨h1, h2⟩
    apply hnone i' hi' h1
    show _ <+: strAt W i'
    rw [← h2]; exact List.take_prefix _ _

theorem ceil_mem {q γ m : ℕ} (hγ : 1 ≤ γ) (h1 : 1 ≤ q) (h2 : q ≤ m * γ) :
    1 ≤ (q + γ - 1) / γ ∧ (q + γ - 1) / γ ≤ m := by
  constructor
  · rw [Nat.le_div_iff_mul_le (by omega)]; omega
  · rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    have : m * γ ≤ γ * m := by rw [mul_comm]
    omega

theorem ceil_blk {j γ e : ℕ} (hγ : 1 ≤ γ) (he1 : 1 ≤ e) (he2 : e ≤ γ) (hj : 1 ≤ j) :
    ((j - 1) * γ + e + γ - 1) / γ = j := by
  apply Nat.div_eq_of_lt_le
  · have : j * γ = (j - 1) * γ + γ := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega]
      ring
    omega
  · have : (j + 1) * γ = (j - 1) * γ + γ + γ := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega]
      ring
    omega

theorem Phi_mem (T : List ℕ) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length) :
    Phi T j ∈ Finset.Icc 1 T.length := by
  have hT : 1 ≤ T.length := (Finset.mem_Icc.1 hj).1.trans (Finset.mem_Icc.1 hj).2
  unfold Phi
  split_ifs with h
  · exact SA_mem T (by simp; omega)
  · have hI := ISA_mem T hj
    have : ISA T j ≠ 1 := by
      intro e; apply h; rw [← e, SA_ISA T hj]
    exact SA_mem T (by simp at hI ⊢; omega)

theorem PhiInv_mem (T : List ℕ) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length) :
    PhiInv T j ∈ Finset.Icc 1 T.length := by
  have hT : 1 ≤ T.length := (Finset.mem_Icc.1 hj).1.trans (Finset.mem_Icc.1 hj).2
  unfold PhiInv
  split_ifs with h
  · exact SA_mem T (by simp; omega)
  · exact SA_mem T (by simp; omega)

theorem cnt_gap (P : ℕ → Prop) [DecidablePred P] {a b : ℕ} (ha : P a) (hb : P b)
    (hc : cnt P a + 1 = cnt P b) : a < b ∧ ∀ h, a < h → h < b → ¬ P h := by
  have hab : a < b := by
    by_contra hc'
    have := cnt_mono P (show b ≤ a by omega); omega
  refine ⟨hab, fun h h1 h2 hh => ?_⟩
  have := cnt_lt P hh h1
  have := cnt_lt P hb h2
  omega

theorem lemma_7_10 (σ m ℓ : ℕ) (hσ : 2 ≤ σ) (hσm : σ ≤ m) (hℓ : 1 ≤ ℓ) (W : List (List ℕ))
    (hW : IsSeq σ m ℓ W) :
    let T := seqToStr σ W
    let k := Nat.clog σ m
    let γ := ℓ + k + 1
    ∀ i p : ℕ, 1 ≤ i → i ≤ m → 1 ≤ p → p ≤ ℓ →
      let q := (i - 1) * γ + ℓ - p + 1
      let q' := Phi T q
      let i' := (q' + γ - 1) / γ
      (1 ≤ q ∧ q ≤ T.length) ∧ (1 ≤ i' ∧ i' ≤ m) ∧
        prefixSpecialPred W i p =
          if i' < i ∧ (strAt W i').take p = (strAt W i).take p then (i' : WithBot ℕ) else ⊥ := by
  intro T k γ i p hi1 him hp1 hpℓ q q' i'
  have hm := hW.1
  set X := (strAt W i).take p with hXdef
  obtain ⟨hWl, hWs⟩ := getD_isStr hW (show i - 1 < m by omega)
  have hXl : X.length = p := by rw [hXdef, List.length_take]; unfold strAt; rw [hWl]; omega
  have hXs : IsStr σ X := fun x hx => hWs x (List.mem_of_mem_take hx)
  have hXne : X ≠ [] := by intro h; rw [h] at hXl; simp at hXl; omega
  have hiH : i ∈ (Finset.Icc 1 m).filter (PP W X) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hi1, him⟩, List.take_prefix _ _⟩
  obtain ⟨hcard, hISA, hSA⟩ := lemma_4_26' hσ hσm hW hXs hXne (by omega)
  obtain ⟨hqmem, -⟩ := pos_suffix hW (X := X) (by omega) hi1 him (List.take_prefix _ _)
  have hqeq : (ℓ + Nat.clog σ m + 1) * i - (Nat.clog σ m + X.length) = q := by
    show _ = (i - 1) * (ℓ + Nat.clog σ m + 1) + ℓ - p + 1
    rw [hXl]
    have : (ℓ + Nat.clog σ m + 1) * i = (i - 1) * (ℓ + Nat.clog σ m + 1) + (ℓ + Nat.clog σ m + 1) := by
      rw [mul_comm]; conv_lhs => rw [show i = (i - 1) + 1 by omega]
      ring
    omega
  rw [hqeq] at hqmem
  have hTl : T.length = m * γ := seqToStr_length hW
  have hq'mem : q' ∈ Finset.Icc 1 T.length := Phi_mem T hqmem
  have hi'mem : 1 ≤ i' ∧ i' ≤ m := by
    have := Finset.mem_Icc.1 hq'mem; rw [hTl] at this
    exact ceil_mem (by omega) this.1 this.2
  refine ⟨Finset.mem_Icc.1 hqmem, hi'mem, ?_⟩
  have hIq := hISA i hiH
  rw [hqeq] at hIq
  by_cases hr : 2 ≤ cnt (PP W X) i
  · 
    have hrt : cnt (PP W X) i - 1 ≤ prefixRank W m X := by
      have := cnt_mono (PP W X) him; rw [prefixRank_eq]; omega
    obtain ⟨j, hj1, hjn, hjP, hjc, hsel⟩ := prefixSelect_spec W X (cnt (PP W X) i - 1) (by omega)
      (by rw [hm]; exact hrt)
    obtain ⟨hji, hgap⟩ := cnt_gap (PP W X) hjP (Finset.mem_filter.1 hiH).2 (by omega)
    have hne : q ≠ SA T 1 := by
      intro e
      have hT1 : 1 ≤ T.length := le_trans (Finset.mem_Icc.1 hqmem).1 (Finset.mem_Icc.1 hqmem).2
      have : ISA T q = 1 := by rw [e]; exact ISA_SA T (Finset.mem_Icc.2 ⟨le_rfl, hT1⟩)
      change ISA (seqToStr σ W) q = 1 at this
      omega
    have hq' : q' = (ℓ + Nat.clog σ m + 1) * j - (Nat.clog σ m + X.length) := by
      show Phi T q = _
      unfold Phi
      rw [if_neg hne]
      change SA (seqToStr σ W) (ISA (seqToStr σ W) q - 1) = _
      rw [hIq, show rangeBeg (X.reverse ++ [σ]) (seqToStr σ W) + cnt (PP W X) i - 1 =
        rangeBeg (X.reverse ++ [σ]) (seqToStr σ W) + (cnt (PP W X) i - 1) by omega,
        hSA _ (by omega) hrt, hsel]
    have hi'j : i' = j := by
      show (q' + γ - 1) / γ = j
      rw [hq', hXl]
      have : (ℓ + Nat.clog σ m + 1) * j - (Nat.clog σ m + p) =
          (j - 1) * (ℓ + Nat.clog σ m + 1) + (ℓ - p + 1) := by
        have : (ℓ + Nat.clog σ m + 1) * j = (j - 1) * (ℓ + Nat.clog σ m + 1) + (ℓ + Nat.clog σ m + 1) := by
          rw [mul_comm]; conv_lhs => rw [show j = (j - 1) + 1 by omega]
          ring
        omega
      rw [this]
      exact ceil_blk (by omega) (by omega) (by omega) hj1
    obtain ⟨h1, h2⟩ := pred_some W (i'' := j) (by unfold strAt; rw [hWl]; exact hpℓ) hjP hj1 hji (fun h a b => hgap h a b)
    rw [h1, hi'j, if_pos ⟨hji, h2⟩]
  · have hc1 : cnt (PP W X) i = 1 := by
      have := cnt_pos (PP W X) (Finset.mem_filter.1 hiH).2 hi1; omega
    have hnone : ∀ h, 1 ≤ h → h < i → ¬ PP W X h := by
      intro h h1 h2 hh
      have := cnt_lt (PP W X) (Finset.mem_filter.1 hiH).2 h2
      have := cnt_pos (PP W X) hh h1
      omega
    obtain ⟨h1, h2⟩ := pred_none W hnone i' hi'mem.1
    rw [h1, if_neg h2]

theorem isSeq_reverse {σ m ℓ : ℕ} {W : List (List ℕ)} (hW : IsSeq σ m ℓ W) : IsSeq σ m ℓ W.reverse :=
  ⟨by rw [List.length_reverse, hW.1], fun x hx => hW.2 x (List.mem_reverse.1 hx)⟩

theorem PP_reverse {m : ℕ} {W : List (List ℕ)} (hm : W.length = m) (X : List ℕ) {ρ : ℕ} (h1 : 1 ≤ ρ)
    (h2 : ρ ≤ m) : PP W.reverse X ρ ↔ PP W X (m + 1 - ρ) := by
  unfold PP
  rw [List.getD_reverse _ (by omega), hm, show m - 1 - (ρ - 1) = m + 1 - ρ - 1 by omega]

theorem lemma_7_19 (σ m ℓ : ℕ) (hσ : 2 ≤ σ) (hσm : σ ≤ m) (hℓ : 1 ≤ ℓ) (W : List (List ℕ))
    (hW : IsSeq σ m ℓ W) :
    let R := W.reverse
    let T := seqToStr σ R
    let k := Nat.clog σ m
    let γ := ℓ + k + 1
    ∀ i p : ℕ, 1 ≤ i → i ≤ m → 1 ≤ p → p ≤ ℓ →
      let q := (m - i) * γ + ℓ - p + 1
      let q' := PhiInv T q
      let i' := m + 1 - (q' + γ - 1) / γ
      (1 ≤ q ∧ q ≤ T.length) ∧ (1 ≤ i' ∧ i' ≤ m) ∧
        prefixSpecialPred W i p =
          if i' < i ∧ (strAt W i').take p = (strAt W i).take p then (i' : WithBot ℕ) else ⊥ := by
  intro R T k γ i p hi1 him hp1 hpℓ q q' i'
  have hm := hW.1
  have hR : IsSeq σ m ℓ R := isSeq_reverse hW
  set X := (strAt W i).take p with hXdef
  obtain ⟨hWl, hWs⟩ := getD_isStr hW (show i - 1 < m by omega)
  have hXl : X.length = p := by rw [hXdef, List.length_take]; unfold strAt; rw [hWl]; omega
  have hXs : IsStr σ X := fun x hx => hWs x (List.mem_of_mem_take hx)
  have hXne : X ≠ [] := by intro h; rw [h] at hXl; simp at hXl; omega
  set ρ := m + 1 - i with hρ
  have hPPρ : PP R X ρ := by
    rw [PP_reverse hm X (by omega) (by omega), show m + 1 - ρ = i by omega]
    exact List.take_prefix _ _
  have hρH : ρ ∈ (Finset.Icc 1 m).filter (PP R X) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, by omega⟩, hPPρ⟩
  obtain ⟨hcard, hISA, hSA⟩ := lemma_4_26' hσ hσm hR hXs hXne (by omega)
  obtain ⟨hqmem, -⟩ := pos_suffix hR (X := X) (by omega) (show 1 ≤ ρ by omega) (by omega) hPPρ
  have hqeq : (ℓ + Nat.clog σ m + 1) * ρ - (Nat.clog σ m + X.length) = q := by
    show _ = (m - i) * (ℓ + Nat.clog σ m + 1) + ℓ - p + 1
    rw [hXl, show ρ = (m - i) + 1 by omega]
    have : (ℓ + Nat.clog σ m + 1) * (m - i + 1) = (m - i) * (ℓ + Nat.clog σ m + 1) + (ℓ + Nat.clog σ m + 1) := by
      ring
    omega
  rw [hqeq] at hqmem
  have hTl : T.length = m * γ := seqToStr_length hR
  have hq'mem : q' ∈ Finset.Icc 1 T.length := PhiInv_mem T hqmem
  have hcm := by
    have := Finset.mem_Icc.1 hq'mem; rw [hTl] at this
    exact ceil_mem (by omega) this.1 this.2
  have hi'mem : 1 ≤ i' ∧ i' ≤ m := by
    show 1 ≤ m + 1 - (q' + γ - 1) / γ ∧ m + 1 - (q' + γ - 1) / γ ≤ m
    omega
  refine ⟨Finset.mem_Icc.1 hqmem, hi'mem, ?_⟩
  have hIq := hISA ρ hρH
  rw [hqeq] at hIq
  by_cases hex : ∃ h, 1 ≤ h ∧ h < i ∧ PP W X h
  · obtain ⟨h, hh1, hhi, hhP⟩ := hex
    have hρh : PP R X (m + 1 - h) := by
      rw [PP_reverse hm X (by omega) (by omega), show m + 1 - (m + 1 - h) = h by omega]; exact hhP
    have hhH : m + 1 - h ∈ (Finset.Icc 1 m).filter (PP R X) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, by omega⟩, hρh⟩
    have hlt := cnt_lt (PP R X) hρh (show ρ < m + 1 - h by omega)
    have hIh := hISA _ hhH
    have hIhle : ISA T ((ℓ + Nat.clog σ m + 1) * (m + 1 - h) - (Nat.clog σ m + X.length)) ≤ T.length := by
      obtain ⟨hmem2, -⟩ := pos_suffix hR (X := X) (by omega) (show 1 ≤ m + 1 - h by omega) (by omega) hρh
      exact ISA_le T hmem2
    have hrt : cnt (PP R X) ρ + 1 ≤ prefixRank R m X := by
      have := cnt_mono (PP R X) (show m + 1 - h ≤ m by omega); rw [prefixRank_eq]; omega
    obtain ⟨j, hj1, hjn, hjP, hjc, hsel⟩ := prefixSelect_spec R X (cnt (PP R X) ρ + 1) (by omega)
      (by rw [hR.1]; exact hrt)
    obtain ⟨hρj, hgap⟩ := cnt_gap (PP R X) hPPρ hjP hjc.symm
    have hRl : R.length = m := hR.1
    have hq' : q' = (ℓ + Nat.clog σ m + 1) * j - (Nat.clog σ m + X.length) := by
      show PhiInv T q = _
      unfold PhiInv
      have hlt2 : ISA T q < T.length := by
        change ISA (seqToStr σ R) q < (seqToStr σ R).length
        change ISA (seqToStr σ R) _ ≤ (seqToStr σ R).length at hIhle
        rw [hIq]; rw [hIh] at hIhle; omega
      rw [if_pos hlt2]
      change SA (seqToStr σ R) (ISA (seqToStr σ R) q + 1) = _
      rw [hIq, Nat.add_assoc, hSA _ (by omega) hrt, hsel]
    have hi'j : i' = m + 1 - j := by
      show m + 1 - (q' + γ - 1) / γ = m + 1 - j
      rw [hq', hXl]
      have : (ℓ + Nat.clog σ m + 1) * j - (Nat.clog σ m + p) =
          (j - 1) * (ℓ + Nat.clog σ m + 1) + (ℓ - p + 1) := by
        have : (ℓ + Nat.clog σ m + 1) * j = (j - 1) * (ℓ + Nat.clog σ m + 1) + (ℓ + Nat.clog σ m + 1) := by
          rw [mul_comm]; conv_lhs => rw [show j = (j - 1) + 1 by omega]
          ring
        omega
      rw [this, ceil_blk (by omega) (by omega) (by omega) hj1]
    have hjm : j ≤ m := by omega
    have hPj : PP W X (m + 1 - j) := (PP_reverse hm X hj1 hjm).1 hjP
    obtain ⟨h1, h2⟩ := pred_some W (i'' := m + 1 - j) (by unfold strAt; rw [hWl]; exact hpℓ) hPj
      (by omega) (by omega) (by
        intro h' a b hh'
        apply hgap (m + 1 - h') (by omega) (by omega)
        rw [PP_reverse hm X (by omega) (by omega), show m + 1 - (m + 1 - h') = h' by omega]
        exact hh')
    rw [h1, hi'j, if_pos ⟨by omega, h2⟩]
  · have hnone : ∀ h, 1 ≤ h → h < i → ¬ PP W X h := fun h a b c => hex ⟨h, a, b, c⟩
    obtain ⟨h1, h2⟩ := pred_none W hnone i' hi'mem.1
    rw [h1, if_neg h2]

end CSQ7

open CentralStrQ CentralStrQ.Supplement ConstTimeISA.Main

theorem solution (σ m ℓ : ℕ) (hσ : 2 ≤ σ) (hσm : σ ≤ m) (hℓ : 1 ≤ ℓ) (W : List (List ℕ))
    (hW : IsSeq σ m ℓ W) (X : List ℕ) (hX : IsStr σ X) (hXne : X ≠ []) (hXℓ : X.length < ℓ)
    (r : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) :
    let T := seqToStr σ W
    let c := σ
    let rangeEnd : List ℕ → ℕ := fun P => rangeBeg P T + ((Finset.Icc 1 T.length).filter fun j =>
      j + P.length ≤ T.length + 1 ∧ factor T j (j + P.length) = P).card
    let bX := rangeBeg (X.reverse ++ [c]) T
    let eX := rangeEnd (X.reverse ++ [c])
    (eX < bX + r → prefixExtMap W r X = none) ∧
    (bX + r ≤ eX →
      (∃! a : ℕ, a < σ ∧ rangeBeg [a] T < LF T (bX + r) ∧ LF T (bX + r) ≤ rangeEnd [a]) ∧
      ∀ a : ℕ, a < σ → rangeBeg [a] T < LF T (bX + r) → LF T (bX + r) ≤ rangeEnd [a] →
        ∃ s : ℕ, prefixExtMap W r X = some (a, s) ∧
          (s : ℤ) = (LF T (bX + r) : ℤ) - rangeBeg ((X ++ [a]).reverse ++ [c]) T) :=
  CSQ7.lemma_7_23 σ m ℓ hσ hσm hℓ W hW X hX hXne hXℓ r hr hrm

