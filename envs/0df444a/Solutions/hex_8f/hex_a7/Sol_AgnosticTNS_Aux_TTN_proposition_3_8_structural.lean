-- Prove2me | solution 1 for AgnosticTNS.Aux.TTN.proposition_3_8_structural
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:52:51.651491+00:00
-- url     : https://prove2.me/submissions/3d3b44f1-3cc3-4172-ad58-dfde68bdb831

import Mathlib
import Definitions.hex_d9.hex_d9.Def_AgnosticTNS_Run_IsValid
import Definitions.hex_4e.hex_1b.Def_AgnosticTNS_Run_psiHat
import Definitions.hex_1c.hex_19.Def_AgnosticTNS_pP
import Definitions.hex_d8.hex_ca.Def_AgnosticTNS_LambdaP
import Definitions.hex_0f.hex_5c.Def_AgnosticTNS_TTN_state
import Definitions.hex_1c.hex_13.Def_AgnosticTNS_TTN_IsOn
import Definitions.hex_95.hex_26.Def_AgnosticTNS_IsRootedSubtreeSeq
open Matrix

namespace AgnosticTNS.TtnAux
open Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {n : ℕ}

/-! ### Learning-sequence structure -/

def desc (Ls : LearningSequence n) (k i : Fin Ls.L) : Prop :=
  Relation.ReflTransGen (fun a b : Fin Ls.L => a ∈ Ls.I b) k i

theorem desc_le (Ls : LearningSequence n) {k i : Fin Ls.L} (h : desc Ls k i) : k ≤ i := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact le_trans ih (le_of_lt (Ls.I_lt _ _ hbc))

theorem desc_trans (Ls : LearningSequence n) {a b c : Fin Ls.L} (h1 : desc Ls a b)
    (h2 : desc Ls b c) : desc Ls a c := Relation.ReflTransGen.trans h1 h2

theorem mem_S_aux (Ls : LearningSequence n) : ∀ (m : ℕ) (i : Fin Ls.L), i.val = m →
    ∀ v, v ∈ Ls.S i ↔ ∃ k, desc Ls k i ∧ v ∈ Ls.F k := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hi v
    rw [Ls.S_eq i, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (h | ⟨c, hc, hv⟩)
      · exact ⟨i, Relation.ReflTransGen.refl, h⟩
      · have hlt : c.val < m := hi ▸ Ls.I_lt i c hc
        obtain ⟨k, hk, hkv⟩ := (ih c.val hlt c rfl v).1 hv
        exact ⟨k, Relation.ReflTransGen.tail hk hc, hkv⟩
    · rintro ⟨k, hk, hkv⟩
      rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hk with h | ⟨c, hkc, hc⟩
      · subst h; exact Or.inl hkv
      · have hlt : c.val < m := hi ▸ Ls.I_lt i c hc
        exact Or.inr ⟨c, hc, (ih c.val hlt c rfl v).2 ⟨k, hkc, hkv⟩⟩

theorem mem_S (Ls : LearningSequence n) (i : Fin Ls.L) (v : Fin n) :
    v ∈ Ls.S i ↔ ∃ k, desc Ls k i ∧ v ∈ Ls.F k := mem_S_aux Ls i.val i rfl v

theorem not_root_of_mem (Ls : LearningSequence n) {k c : Fin Ls.L} (h : k ∈ Ls.I c) :
    k.val ≠ Ls.L - 1 := by
  intro hk
  apply Ls.root_no_parent c
  have : k = ⟨Ls.L - 1, by have := Ls.L_pos; omega⟩ := Fin.ext hk
  rw [← this]; exact h

theorem parent_eq (Ls : LearningSequence n) {k j j' : Fin Ls.L} (h : k ∈ Ls.I j)
    (h' : k ∈ Ls.I j') : j = j' :=
  (Ls.parent_unique k (not_root_of_mem Ls h)).unique h h'

theorem desc_chain (Ls : LearningSequence n) {k i : Fin Ls.L} (h : desc Ls k i) :
    ∀ j, desc Ls k j → desc Ls i j ∨ desc Ls j i := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro j hj; exact Or.inl hj
  | head h' hrest ih =>
    rename_i a c
    intro j hj
    rcases Relation.ReflTransGen.cases_head hj with h | ⟨c', hac', hc'j⟩
    · subst h
      exact Or.inr (Relation.ReflTransGen.head h' hrest)
    · have : c = c' := parent_eq Ls h' hac'
      subst this
      exact ih j hc'j

theorem nested_or_disjoint (Ls : LearningSequence n) (i j : Fin Ls.L) :
    Disjoint (Ls.S i) (Ls.S j) ∨ desc Ls i j ∨ desc Ls j i := by
  by_cases hd : Disjoint (Ls.S i) (Ls.S j)
  · exact Or.inl hd
  · right
    obtain ⟨v, hvi, hvj⟩ := Finset.not_disjoint_iff.1 hd
    obtain ⟨k, hk, hkv⟩ := (mem_S Ls i v).1 hvi
    obtain ⟨k', hk', hkv'⟩ := (mem_S Ls j v).1 hvj
    have hkk : k = k' := by
      by_contra hne
      exact Finset.disjoint_left.1 (Ls.F_disjoint k k' hne) hkv hkv'
    subst hkk
    exact desc_chain Ls hk j hk'

variable (Ls : LearningSequence n)

/-- the parent step -/
def par (k : Fin Ls.L) : Option (Fin Ls.L) :=
  if h : ∃ j, k ∈ Ls.I j then some h.choose else none

theorem par_eq_some {k j : Fin Ls.L} : par Ls k = some j ↔ k ∈ Ls.I j := by
  unfold par
  split_ifs with h
  · constructor
    · intro e; rw [← Option.some_inj.1 e]; exact h.choose_spec
    · intro hj; rw [parent_eq Ls h.choose_spec hj]
  · simp only [false_iff]; intro hj; exact h ⟨j, hj⟩

theorem root_val : (Ls.root).val = Ls.L - 1 := rfl

theorem par_eq_none {k : Fin Ls.L} : par Ls k = none ↔ k = Ls.root := by
  unfold par
  split_ifs with h
  · simp only [false_iff]
    rintro rfl
    obtain ⟨j, hj⟩ := h
    exact Ls.root_no_parent j hj
  · simp only [true_iff]
    by_contra hne
    have : k.val ≠ Ls.L - 1 := fun hk => hne (Fin.ext hk)
    obtain ⟨i, hi, _⟩ := Ls.parent_unique k this
    exact h ⟨i, hi⟩

theorem le_root (k : Fin Ls.L) : k ≤ Ls.root := by
  rw [Fin.le_def, root_val]; omega

theorem exists_home (v : Fin n) : ∃ k, v ∈ Ls.F k := by
  have h := Ls.S_root
  have : v ∈ Ls.S Ls.root := by
    rw [show Ls.S Ls.root = Finset.univ from h]; exact Finset.mem_univ v
  obtain ⟨k, _, hk⟩ := (mem_S Ls _ v).1 this
  exact ⟨k, hk⟩

def home (v : Fin n) : Fin Ls.L := (exists_home Ls v).choose

theorem home_spec (v : Fin n) : v ∈ Ls.F (home Ls v) := (exists_home Ls v).choose_spec

theorem home_eq {v : Fin n} {k : Fin Ls.L} (h : v ∈ Ls.F k) : home Ls v = k := by
  by_contra hne
  exact Finset.disjoint_left.1 (Ls.F_disjoint _ _ hne) (home_spec Ls v) h

theorem home_iff (v : Fin n) (k : Fin Ls.L) : home Ls v = k ↔ v ∈ Ls.F k :=
  ⟨fun h => h ▸ home_spec Ls v, home_eq Ls⟩

variable {Ls}

theorem M_sub_S (R : Fin Ls.L → Finset (Fin n)) (hR : ∀ j, R j ⊆ Mset Ls R j) :
    ∀ m (j : Fin Ls.L), j.val = m → Mset Ls R j ⊆ Ls.S j := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro j hj
    unfold Mset
    rw [Ls.S_eq j]
    apply Finset.union_subset_union subset_rfl
    intro v hv
    simp only [Finset.mem_biUnion] at hv ⊢
    obtain ⟨c, hc, hv⟩ := hv
    exact ⟨c, hc, ih c.val (hj ▸ Ls.I_lt j c hc) c rfl (hR c hv)⟩

theorem MsubS (R : Fin Ls.L → Finset (Fin n)) (hR : ∀ j, R j ⊆ Mset Ls R j) (j : Fin Ls.L) :
    Mset Ls R j ⊆ Ls.S j := M_sub_S R hR j.val j rfl

theorem RsubS (R : Fin Ls.L → Finset (Fin n)) (hR : ∀ j, R j ⊆ Mset Ls R j) (j : Fin Ls.L) :
    R j ⊆ Ls.S j := (hR j).trans (MsubS R hR j)

theorem F_disj_M (R : Fin Ls.L → Finset (Fin n)) (hR : ∀ j, R j ⊆ Mset Ls R j)
    {t k : Fin Ls.L} (hk : k < t) : Disjoint (Ls.F t) (Mset Ls R k) := by
  rw [Finset.disjoint_left]
  intro q hqF hqM
  obtain ⟨j, hj, hqj⟩ := (mem_S Ls k q).1 (MsubS R hR k hqM)
  have hjt : j ≠ t := by
    intro h; subst h; exact absurd (lt_of_le_of_lt (desc_le Ls hj) hk) (lt_irrefl _)
  exact Finset.disjoint_left.1 (Ls.F_disjoint _ _ hjt) hqj hqF

theorem R_disj_M (R : Fin Ls.L → Finset (Fin n)) (hR : ∀ j, R j ⊆ Mset Ls R j)
    {c t k : Fin Ls.L} (hc : c ∈ Ls.I t) (hck : c < k) (hkt : k < t) :
    Disjoint (R c) (Mset Ls R k) := by
  rw [Finset.disjoint_left]
  intro q hqR hqM
  have h1 := RsubS R hR c hqR
  have h2 := MsubS R hR k hqM
  rcases nested_or_disjoint Ls c k with hd | hd | hd
  · exact Finset.disjoint_left.1 hd h1 h2
  · rcases Relation.ReflTransGen.cases_head hd with h | ⟨c'', hcc, hck'⟩
    · subst h; exact lt_irrefl _ hck
    · have : c'' = t := parent_eq Ls hcc hc
      subst this
      exact absurd (lt_of_le_of_lt (desc_le Ls hck') hkt) (lt_irrefl _)
  · exact absurd (lt_of_le_of_lt (desc_le Ls hd) hck) (lt_irrefl _)

theorem R_disj_R (R : Fin Ls.L → Finset (Fin n)) (hR : ∀ j, R j ⊆ Mset Ls R j)
    {t c c' : Fin Ls.L} (hc : c ∈ Ls.I t) (hc' : c' ∈ Ls.I t) (hne : c ≠ c') :
    Disjoint (R c) (R c') :=
  Finset.disjoint_of_subset_left (RsubS R hR c)
    (Finset.disjoint_of_subset_right (RsubS R hR c') (Ls.S_disjoint t c hc c' hc' hne))

theorem M_cases (R : Fin Ls.L → Finset (Fin n)) {t : Fin Ls.L} {q : Fin n}
    (hq : q ∈ Mset Ls R t) : q ∈ Ls.F t ∨ ∃ c, c ∈ Ls.I t ∧ q ∈ R c := by
  unfold Mset at hq
  rw [Finset.mem_union, Finset.mem_biUnion] at hq
  rcases hq with h | ⟨c, hc, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨c, hc, h⟩

theorem R_sub_Mpar (R : Fin Ls.L → Finset (Fin n)) {c t : Fin Ls.L} (hc : c ∈ Ls.I t) :
    R c ⊆ Mset Ls R t := by
  intro q hq; unfold Mset
  rw [Finset.mem_union, Finset.mem_biUnion]; exact Or.inr ⟨c, hc, hq⟩

theorem F_sub_M (R : Fin Ls.L → Finset (Fin n)) (t : Fin Ls.L) : Ls.F t ⊆ Mset Ls R t := by
  intro q hq; unfold Mset; rw [Finset.mem_union]; exact Or.inl hq

theorem not_mem_I_self (t : Fin Ls.L) : t ∉ Ls.I t := fun h => lt_irrefl _ (Ls.I_lt t t h)

/-! ### Runs -/

variable {d : ℕ} [NeZero d]

theorem R_sub_M_of_valid (run : Run d n Ls) (p Λ : Fin Ls.L → ℕ) (hv : run.IsValid p Λ)
    (j : Fin Ls.L) : run.R j ⊆ Mset Ls run.R j := by
  by_cases h : (Mset Ls run.R j).card ≤ p j
  · rw [hv.1 j h]
  · exact (hv.2.1 j (by omega)).1

abbrev Bt (run : Run d n Ls) (s : Fin Ls.L) := ↥(run.R s) → Fin d

def ownExt (run : Run d n Ls) (t : Fin Ls.L) (a : Bt run t) : ↥(Mset Ls run.R t) → Fin d :=
  fun q => if h : q.1 ∈ run.R t then a ⟨q.1, h⟩ else 0

def ystep (run : Run d n Ls) (t : Fin Ls.L) (a : Bt run t) (y : Fin n → Fin d) :
    Fin n → Fin d :=
  fun q => if h : q ∈ run.R t then a ⟨q, h⟩ else if q ∈ Mset Ls run.R t then 0 else y q

def yy (run : Run d n Ls) (x : Fin n → Fin d) (a : ∀ s, Bt run s) : ℕ → Fin n → Fin d
  | 0 => x
  | t + 1 => if h : t < Ls.L then ystep run ⟨t, h⟩ (a ⟨t, h⟩) (yy run x a t) else yy run x a t

variable (run : Run d n Ls) (hR : ∀ j, run.R j ⊆ Mset Ls run.R j)
include hR

theorem yy_succ_out (x : Fin n → Fin d) (a : ∀ s, Bt run s) (t : ℕ) (q : Fin n)
    (hq : ∀ h : t < Ls.L, q ∉ Mset Ls run.R ⟨t, h⟩) : yy run x a (t + 1) q = yy run x a t q := by
  simp only [yy]
  split_ifs with h
  · have hq' := hq h
    have hqR : q ∉ run.R ⟨t, h⟩ := fun hh => hq' (hR _ hh)
    simp only [ystep, dif_neg hqR, if_neg hq']
  · rfl

theorem yy_succ_in (x : Fin n → Fin d) (a : ∀ s, Bt run s) (t : Fin Ls.L) (q : Fin n)
    (hq : q ∈ Mset Ls run.R t) :
    yy run x a (t.val + 1) q = ownExt run t (a t) ⟨q, hq⟩ := by
  simp only [yy, dif_pos t.isLt]
  simp only [ystep, ownExt]
  split_ifs <;> rfl

theorem yy_frozen (x : Fin n → Fin d) (a : ∀ s, Bt run s) (q : Fin n) (t1 : ℕ) :
    ∀ t2, t1 ≤ t2 → (∀ k : Fin Ls.L, t1 ≤ k.val → k.val < t2 → q ∉ Mset Ls run.R k) →
      yy run x a t2 q = yy run x a t1 q := by
  intro t2 h12
  induction t2, h12 using Nat.le_induction with
  | base => intro _; rfl
  | succ t2 h12 ih =>
    intro hk
    rw [yy_succ_out run hR x a t2 q (fun h => hk ⟨t2, h⟩ h12 (Nat.lt_succ_self _))]
    exact ih (fun k h1 h2 => hk k h1 (by omega))

theorem yy_indep (x : Fin n → Fin d) (a a' : ∀ s, Bt run s) (q : Fin n) :
    ∀ t, (∀ s : Fin Ls.L, s.val < t → ∀ h : q ∈ run.R s, a s ⟨q, h⟩ = a' s ⟨q, h⟩) →
      yy run x a t q = yy run x a' t q := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro hs
    simp only [yy]
    split_ifs with h
    · simp only [ystep]
      split_ifs with h1 h2
      · exact hs ⟨t, h⟩ (Nat.lt_succ_self _) h1
      · rfl
      · exact ih (fun s hs' => hs s (by omega))
    · exact ih (fun s hs' => hs s (by omega))

end


noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ}

/-! ### Generic sums -/

def AgreeOut {κ : Type*} {β : κ → Type*} (X : Finset κ) (b a : ∀ s, β s) : Prop :=
  ∀ s, s ∉ X → b s = a s

theorem sum_agree_union {κ : Type*} [Fintype κ] [DecidableEq κ] {β : κ → Type*} [∀ s, Fintype (β s)]
    (X Y : Finset κ) (hXY : Disjoint X Y) (a : ∀ s, β s) (F : (∀ s, β s) → ℂ) :
    ∑ b, (if AgreeOut (X ∪ Y) b a then F b else 0) =
      ∑ a', (if AgreeOut Y a' a then ∑ b, (if AgreeOut X b a' then F b else 0) else 0) := by
  have h1 : ∀ a' : (∀ s, β s), (if AgreeOut Y a' a then ∑ b, (if AgreeOut X b a' then F b else 0)
      else 0) = ∑ b, (if AgreeOut Y a' a ∧ AgreeOut X b a' then F b else 0) := by
    intro a'
    by_cases h : AgreeOut Y a' a
    · simp only [h, if_true, true_and]
    · simp only [h, if_false, false_and, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl (fun a' _ => h1 a'), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_eq_single (fun s => if s ∈ Y then b s else a s)]
  · by_cases hb : AgreeOut (X ∪ Y) b a
    · rw [if_pos hb, if_pos]
      refine ⟨fun s hs => by simp [hs], fun s hs => ?_⟩
      by_cases hsY : s ∈ Y
      · simp [hsY]
      · simp only [hsY, if_false]
        exact hb s (by simp [hs, hsY])
    · rw [if_neg hb, if_neg]
      rintro ⟨_, h2⟩
      apply hb
      intro s hs
      simp only [Finset.mem_union, not_or] at hs
      have := h2 s hs.1
      simpa [hs.2] using this
  · intro a' _ hne
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hne
    funext s
    by_cases hs : s ∈ Y
    · simp only [hs, if_true]
      exact (h2 s (Finset.disjoint_right.1 hXY hs)).symm
    · simp only [hs, if_false]
      exact h1 s hs
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### The compression products -/

variable {Ls : LearningSequence n} {d : ℕ} [NeZero d]

theorem filter_succ (L t : ℕ) (C : Fin L → Prop) [DecidablePred C] :
    (List.finRange L).filter (fun j => decide (j.val < t + 1 ∧ C j)) =
      (List.finRange L).filter (fun j => decide (j.val < t ∧ C j)) ++
        (if h : t < L then (if C ⟨t, h⟩ then [⟨t, h⟩] else []) else []) := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · exact (List.pairwise_lt_finRange L).filter _
  · rw [List.pairwise_append]
    refine ⟨(List.pairwise_lt_finRange L).filter _, ?_, ?_⟩
    · split_ifs <;> simp
    · intro a ha b hb
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha
      split_ifs at hb with h1 h2 <;> simp at hb
      subst hb; exact Fin.lt_def.2 ha.1
  · intro a
    simp only [List.mem_append, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
      · exact Or.inl ⟨h, h2⟩
      · right
        have ht : t < L := h ▸ a.2
        rw [dif_pos ht]
        have : a = ⟨t, ht⟩ := Fin.ext h
        subst this
        simp [h2]
    · rintro (⟨h1, h2⟩ | h)
      · exact ⟨by omega, h2⟩
      · split_ifs at h with h1 h2 <;> simp at h
        subst h; exact ⟨by simp, h2⟩

def Uc (run : Run d n Ls) (p : Fin Ls.L → ℕ) (t : ℕ) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  ((List.finRange Ls.L).filter fun j => j.val < t ∧ p j < (Mset Ls run.R j).card).foldl
    (fun U j => embedOp (Mset Ls run.R j) (run.U j) * U) 1

def Est (run : Run d n Ls) (p : Fin Ls.L → ℕ) (t : Fin Ls.L) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  if p t < (Mset Ls run.R t).card then embedOp (Mset Ls run.R t) (run.U t) else 1

theorem Uc_succ' (run : Run d n Ls) (p : Fin Ls.L → ℕ) (t : ℕ) :
    Uc run p (t + 1) = if h : t < Ls.L then Est run p ⟨t, h⟩ * Uc run p t else Uc run p t := by
  unfold Uc Est
  rw [filter_succ Ls.L t (fun j => p j < (Mset Ls run.R j).card), List.foldl_append]
  split_ifs <;> simp

theorem Uc_succ (run : Run d n Ls) (p : Fin Ls.L → ℕ) (t : Fin Ls.L) :
    Uc run p (t.val + 1) = Est run p t * Uc run p t.val := by
  rw [Uc_succ', dif_pos t.isLt]

theorem Uc_zero (run : Run d n Ls) (p : Fin Ls.L → ℕ) : Uc run p 0 = 1 := by
  unfold Uc; simp

theorem Uc_L (run : Run d n Ls) (p : Fin Ls.L → ℕ) : Uc run p Ls.L = run.Ucomp p := by
  unfold Uc Run.Ucomp
  congr 1
  apply List.filter_congr
  intro j _
  simp [j.isLt]

theorem Uc_support (run : Run d n Ls) (p : Fin Ls.L → ℕ) :
    ∀ t (z x : Fin n → Fin d), Uc run p t z x ≠ 0 → ∀ q,
      (∀ k : Fin Ls.L, k.val < t → q ∉ Mset Ls run.R k) → z q = x q := by
  intro t
  induction t with
  | zero =>
    intro z x h q _
    rw [Uc_zero, Matrix.one_apply] at h
    split_ifs at h with hzx
    · rw [hzx]
    · exact absurd rfl h
  | succ t ih =>
    intro z x h q hq
    rw [Uc_succ'] at h
    split_ifs at h with ht
    · rw [Matrix.mul_apply] at h
      obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have hE := left_ne_zero_of_mul hw
      have hU := right_ne_zero_of_mul hw
      have hwx := ih w x hU q (fun k hk => hq k (by omega))
      have hqM := hq ⟨t, ht⟩ (Nat.lt_succ_self _)
      rw [← hwx]
      unfold Est at hE
      split_ifs at hE
      · unfold embedOp at hE
        rw [Matrix.of_apply] at hE
        split_ifs at hE with hag
        · exact hag q hqM
        · exact absurd rfl hE
      · rw [Matrix.one_apply] at hE
        split_ifs at hE with hzw
        · rw [hzw]
        · exact absurd rfl hE
    · exact ih z x h q (fun k hk => hq k (by omega))

/-! ### Node tensors -/

def mconf (run : Run d n Ls) (t : Fin Ls.L) (x : Fin n → Fin d) (b : ∀ s, Bt run s) :
    ↥(Mset Ls run.R t) → Fin d :=
  fun q => if q.1 ∈ Ls.F t then x q.1 else
    if h : ∃ c, c ∈ Ls.I t ∧ q.1 ∈ run.R c then b h.choose ⟨q.1, h.choose_spec.2⟩ else 0

def Tn (run : Run d n Ls) (p : Fin Ls.L → ℕ) (t : Fin Ls.L) (x : Fin n → Fin d)
    (b : ∀ s, Bt run s) : ℂ :=
  if p t < (Mset Ls run.R t).card then star (run.U t (ownExt run t (b t)) (mconf run t x b))
  else if mconf run t x b = ownExt run t (b t) then 1 else 0

theorem Tn_congr (run : Run d n Ls) (p : Fin Ls.L → ℕ) (t : Fin Ls.L) (x x' : Fin n → Fin d)
    (b b' : ∀ s, Bt run s) (hx : ∀ q ∈ Ls.F t, x q = x' q) (hbt : b t = b' t)
    (hbc : ∀ c ∈ Ls.I t, b c = b' c) : Tn run p t x b = Tn run p t x' b' := by
  have hm : mconf run t x b = mconf run t x' b' := by
    funext q
    unfold mconf
    split_ifs with h1 h2
    · exact hx _ h1
    · exact congrFun (hbc _ h2.choose_spec.1) _
    · rfl
  unfold Tn
  rw [hm, hbt]

def Free (Ls : LearningSequence n) (t : ℕ) : Finset (Fin Ls.L) :=
  Finset.univ.filter fun k => k.val < t ∧ ∃ j, k ∈ Ls.I j ∧ j.val < t

theorem Free_zero : Free Ls 0 = ∅ := by
  ext k; simp [Free]

theorem Free_succ (t : Fin Ls.L) : Free Ls (t.val + 1) = Free Ls t.val ∪ Ls.I t := by
  ext k
  simp only [Free, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨hk, j, hj, hjt⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hjt with h | h
    · exact Or.inl ⟨lt_trans (Ls.I_lt j k hj) h, j, hj, h⟩
    · right; have : j = t := Fin.ext h
      subst this; exact hj
  · rintro (⟨hk, j, hj, hjt⟩ | h)
    · exact ⟨by omega, j, hj, by omega⟩
    · exact ⟨by have := Ls.I_lt t k h; rw [Fin.lt_def] at this; omega, t, h, Nat.lt_succ_self _⟩

theorem Free_disj (t : Fin Ls.L) : Disjoint (Free Ls t.val) (Ls.I t) := by
  rw [Finset.disjoint_left]
  intro k hk hkt
  simp only [Free, Finset.mem_filter, Finset.mem_univ, true_and] at hk
  obtain ⟨_, j, hj, hjt⟩ := hk
  have := parent_eq Ls hj hkt
  subst this; exact lt_irrefl _ hjt

theorem not_mem_Free_self (t : Fin Ls.L) : t ∉ Free Ls t.val := by
  simp [Free]

theorem prod_filter_succ (f : Fin Ls.L → ℂ) (t : Fin Ls.L) :
    ∏ k ∈ Finset.univ.filter (fun k : Fin Ls.L => k.val < t.val + 1), f k =
      f t * ∏ k ∈ Finset.univ.filter (fun k : Fin Ls.L => k.val < t.val), f k := by
  have : Finset.univ.filter (fun k : Fin Ls.L => k.val < t.val + 1) =
      insert t (Finset.univ.filter (fun k : Fin Ls.L => k.val < t.val)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h; rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
      · exact Or.inr h
      · exact Or.inl (Fin.ext h)
    · rintro (rfl | h) <;> omega
  rw [this, Finset.prod_insert (by simp)]


/-! ### The contraction identity -/

section Claim
variable (run : Run d n Ls) (p : Fin Ls.L → ℕ) (hR : ∀ j, run.R j ⊆ Mset Ls run.R j)
include hR

theorem yF (x : Fin n → Fin d) (a : ∀ s, Bt run s) (t : Fin Ls.L) (q : Fin n)
    (hq : q ∈ Ls.F t) : yy run x a t.val q = x q := by
  have := yy_frozen run hR x a q 0 t.val (Nat.zero_le _)
    (fun k _ hk => Finset.disjoint_left.1 (F_disj_M run.R hR (Fin.lt_def.2 hk)) hq)
  rw [this]; rfl

theorem yR (x : Fin n → Fin d) (a : ∀ s, Bt run s) (t : Fin Ls.L) {c : Fin Ls.L}
    (hc : c ∈ Ls.I t) {q : Fin n} (hq : q ∈ run.R c) : yy run x a t.val q = a c ⟨q, hq⟩ := by
  have hct := Ls.I_lt t c hc
  rw [Fin.lt_def] at hct
  have h1 := yy_succ_in run hR x a c q (hR c hq)
  have h2 := yy_frozen run hR x a q (c.val + 1) t.val (by omega)
    (fun k h1 h2 => Finset.disjoint_left.1
      (R_disj_M run.R hR hc (Fin.lt_def.2 (by omega)) (Fin.lt_def.2 h2)) hq)
  rw [h2, h1]
  simp [ownExt, hq]

theorem yOut (x : Fin n → Fin d) (a a' : ∀ s, Bt run s) (t : Fin Ls.L)
    (hag : AgreeOut (Ls.I t) a' a) (q : Fin n) (hq : q ∉ Mset Ls run.R t) :
    yy run x a' t.val q = yy run x a t.val q := by
  apply yy_indep run hR x a' a q t.val
  intro s _ h
  have hs : s ∉ Ls.I t := fun hs => hq (R_sub_Mpar run.R hs h)
  rw [hag s hs]

theorem ySucc_out (x : Fin n → Fin d) (a : ∀ s, Bt run s) (t : Fin Ls.L) (q : Fin n)
    (hq : q ∉ Mset Ls run.R t) : yy run x a (t.val + 1) q = yy run x a t.val q :=
  yy_succ_out run hR x a t.val q (fun _ => hq)

theorem key_step (x : Fin n → Fin d) (a : ∀ s, Bt run s) (t : Fin Ls.L) :
    ∑ z, (Uc run p t.val)ᴴ x z * (Est run p t)ᴴ z (yy run x a (t.val + 1)) =
      ∑ a', if AgreeOut (Ls.I t) a' a then
        Tn run p t x a' * (Uc run p t.val)ᴴ x (yy run x a' t.val) else 0 := by
  have hEst : ∀ a', AgreeOut (Ls.I t) a' a →
      (Est run p t)ᴴ (yy run x a' t.val) (yy run x a (t.val + 1)) = Tn run p t x a' := by
    intro a' hag
    have ha't : a' t = a t := hag t (not_mem_I_self t)
    have hyM : ∀ q (hq : q ∈ Mset Ls run.R t),
        yy run x a' t.val q = mconf run t x a' ⟨q, hq⟩ := by
      intro q hq
      unfold mconf
      split_ifs with h1 h2
      · exact yF run hR x a' t q h1
      · exact yR run hR x a' t h2.choose_spec.1 h2.choose_spec.2
      · exfalso
        rcases M_cases run.R hq with h | ⟨c, hc, hqc⟩
        · exact h1 h
        · exact h2 ⟨c, hc, hqc⟩
    have hy'M : ∀ q (hq : q ∈ Mset Ls run.R t),
        yy run x a (t.val + 1) q = ownExt run t (a t) ⟨q, hq⟩ :=
      fun q hq => yy_succ_in run hR x a t q hq
    have hoff : ∀ q, q ∉ Mset Ls run.R t → yy run x a' t.val q = yy run x a (t.val + 1) q := by
      intro q hq
      rw [yOut run hR x a a' t hag q hq, ySucc_out run hR x a t q hq]
    unfold Est
    split_ifs with hc
    · rw [conjTranspose_apply]
      unfold embedOp
      rw [of_apply, if_pos (fun i hi => (hoff i hi).symm)]
      unfold Tn
      rw [if_pos hc]
      congr 2
      · funext q; rw [hy'M q.1 q.2, ha't]
      · funext q; exact hyM q.1 q.2
    · rw [conjTranspose_one, one_apply]
      unfold Tn
      rw [if_neg hc]
      have hiff : (yy run x a' t.val = yy run x a (t.val + 1)) ↔
          (mconf run t x a' = ownExt run t (a' t)) := by
        constructor
        · intro h; funext q
          rw [← hyM q.1 q.2, h, hy'M q.1 q.2, ha't]
        · intro h; funext q
          by_cases hq : q ∈ Mset Ls run.R t
          · rw [hyM q hq, congrFun h ⟨q, hq⟩, hy'M q hq, ha't]
          · exact hoff q hq
      by_cases h : yy run x a' t.val = yy run x a (t.val + 1)
      · rw [if_pos h, if_pos (hiff.1 h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]
  have hinj : Set.InjOn (fun a' => yy run x a' t.val)
      (↑(Finset.univ.filter fun a' : (∀ s, Bt run s) => AgreeOut (Ls.I t) a' a)) := by
    intro a1 h1 a2 h2 heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at h1 h2
    have heq' : yy run x a1 t.val = yy run x a2 t.val := heq
    funext s
    by_cases hs : s ∈ Ls.I t
    · funext q
      have e1 := yR run hR x a1 t hs q.2
      have e2 := yR run hR x a2 t hs q.2
      show a1 s ⟨q.1, q.2⟩ = a2 s ⟨q.1, q.2⟩
      rw [← e1, ← e2, heq']
    · rw [h1 s hs, h2 s hs]
  have hsurj : ∀ z, (Uc run p t.val)ᴴ x z * (Est run p t)ᴴ z (yy run x a (t.val + 1)) ≠ 0 →
      z ∈ (Finset.univ.filter fun a' : (∀ s, Bt run s) => AgreeOut (Ls.I t) a' a).image
        (fun a' => yy run x a' t.val) := by
    intro z hz
    have hV := left_ne_zero_of_mul hz
    have hE := right_ne_zero_of_mul hz
    have hU : Uc run p t.val z x ≠ 0 := by
      intro h; apply hV; rw [conjTranspose_apply, h, star_zero]
    have hzF : ∀ q ∈ Ls.F t, z q = x q := fun q hq =>
      Uc_support run p t.val z x hU q
        (fun k hk => Finset.disjoint_left.1 (F_disj_M run.R hR (Fin.lt_def.2 hk)) hq)
    have hzoff : ∀ q, q ∉ Mset Ls run.R t → z q = yy run x a (t.val + 1) q := by
      unfold Est at hE
      split_ifs at hE with hc
      · rw [conjTranspose_apply] at hE
        unfold embedOp at hE
        rw [of_apply] at hE
        split_ifs at hE with hag
        · intro q hq; exact (hag q hq).symm
        · simp at hE
      · rw [conjTranspose_one, one_apply] at hE
        split_ifs at hE with hzy
        · intro q _; rw [hzy]
        · exact absurd rfl hE
    refine Finset.mem_image.2 ⟨fun s => if s ∈ Ls.I t then (fun r => z r.1) else a s, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro s hs; simp [hs]
    · funext q
      by_cases hq : q ∈ Mset Ls run.R t
      · rcases M_cases run.R hq with hF | ⟨c, hc, hqc⟩
        · rw [yF run hR _ _ t q hF, hzF q hF]
        · rw [yR run hR _ _ t hc hqc]; simp [hc]
      · have hag : AgreeOut (Ls.I t)
            (fun s => if s ∈ Ls.I t then (fun r : ↥(run.R s) => z r.1) else a s) a := by
          intro s hs; simp [hs]
        rw [yOut run hR x a _ t hag q hq, ← ySucc_out run hR x a t q hq]
        exact (hzoff q hq).symm
  rw [← Finset.sum_filter]
  rw [← Finset.sum_subset (Finset.subset_univ _)
    (fun z _ hz => by by_contra h; exact hz (hsurj z h))]
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl (fun a' ha' => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha'
  rw [hEst a' ha', mul_comm]

theorem claim (x : Fin n → Fin d) : ∀ t, t ≤ Ls.L → ∀ a : (∀ s, Bt run s),
    ∑ b, (if AgreeOut (Free Ls t) b a then
      ∏ k ∈ Finset.univ.filter (fun k : Fin Ls.L => k.val < t), Tn run p k x b else 0) =
      (Uc run p t)ᴴ x (yy run x a t) := by
  intro t
  induction t with
  | zero =>
    intro _ a
    have h0 : ∀ b : (∀ s, Bt run s), AgreeOut (Free Ls 0) b a ↔ b = a := by
      intro b; rw [Free_zero]
      exact ⟨fun h => funext fun s => h s (Finset.notMem_empty s), fun h s _ => h ▸ rfl⟩
    simp only [h0]
    rw [Finset.sum_ite_eq']
    simp [Uc_zero, yy]
  | succ t ih =>
    intro ht a
    let T : Fin Ls.L := ⟨t, by omega⟩
    have e1 : Free Ls (t + 1) = Free Ls t ∪ Ls.I T := Free_succ T
    have e2 : Uc run p (t + 1) = Est run p T * Uc run p t := Uc_succ run p T
    have e3 : ∑ z, (Uc run p t)ᴴ x z * (Est run p T)ᴴ z (yy run x a (t + 1)) =
      ∑ a', if AgreeOut (Ls.I T) a' a then
        Tn run p T x a' * (Uc run p t)ᴴ x (yy run x a' t) else 0 := key_step run p hR x a T
    have e4 : ∀ b : (∀ s, Bt run s),
        ∏ k ∈ Finset.univ.filter (fun k : Fin Ls.L => k.val < t + 1), Tn run p k x b =
        Tn run p T x b * ∏ k ∈ Finset.univ.filter (fun k : Fin Ls.L => k.val < t), Tn run p k x b :=
      fun b => prod_filter_succ (fun k => Tn run p k x b) T
    have hdisj : Disjoint (Free Ls t) (Ls.I T) := Free_disj T
    have hnT : T ∉ Free Ls t := not_mem_Free_self T
    rw [e1]
    refine (sum_agree_union (Free Ls t) (Ls.I T) hdisj a
      (fun b => ∏ k ∈ Finset.univ.filter (fun k : Fin Ls.L => k.val < t + 1), Tn run p k x b)).trans ?_
    rw [e2, conjTranspose_mul, mul_apply, e3]
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    split_ifs with hag
    · rw [← ih (by omega) a', Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      split_ifs with hb
      · rw [e4]
        congr 1
        apply Tn_congr run p T x x b a' (fun _ _ => rfl) (hb T hnT)
        intro c hc
        exact hb c (fun hc' => Finset.disjoint_left.1 hdisj hc' hc)
      · simp
    · rfl

theorem yy_L (x : Fin n → Fin d) (a : ∀ s, Bt run s) (q : Fin n) :
    yy run x a Ls.L q = if h : q ∈ run.R Ls.root then a Ls.root ⟨q, h⟩ else 0 := by
  obtain ⟨k0, hk0, hmax⟩ : ∃ k0, q ∈ Mset Ls run.R k0 ∧ ∀ k, q ∈ Mset Ls run.R k → k ≤ k0 := by
    let K := Finset.univ.filter (fun k : Fin Ls.L => q ∈ Mset Ls run.R k)
    have hne : K.Nonempty :=
      ⟨home Ls q, by simp only [K, Finset.mem_filter, Finset.mem_univ, true_and];
                     exact F_sub_M _ _ (home_spec Ls q)⟩
    exact ⟨K.max' hne, (Finset.mem_filter.1 (K.max'_mem hne)).2,
      fun k hk => K.le_max' k (by simp [K, hk])⟩
  have e1 : yy run x a Ls.L q = yy run x a (k0.val + 1) q :=
    yy_frozen run hR x a q (k0.val + 1) Ls.L (by omega)
      (fun k h1 h2 hk => absurd (hmax k hk) (by rw [not_le, Fin.lt_def]; omega))
  rw [e1, yy_succ_in run hR x a k0 q hk0]
  unfold ownExt
  dsimp only
  by_cases hq : q ∈ run.R k0
  · have : k0 = Ls.root := by
      by_contra hne
      obtain ⟨j, hj⟩ : ∃ j, par Ls k0 = some j := by
        cases h : par Ls k0 with
        | none => exact absurd ((par_eq_none Ls).1 h) hne
        | some j => exact ⟨j, rfl⟩
      have hjI := (par_eq_some Ls).1 hj
      have := hmax j (R_sub_Mpar run.R hjI hq)
      exact absurd (Ls.I_lt j k0 hjI) (not_lt.2 this)
    subst this
    rw [dif_pos hq]
  · rw [dif_neg hq, dif_neg]
    intro hqr
    apply hq
    have : k0 = Ls.root := le_antisymm (le_root Ls k0) (hmax _ (hR _ hqr))
    subst this; exact hqr

theorem state_eq (x : Fin n → Fin d) :
    ∑ b : (∀ s, Bt run s), (∏ s, Tn run p s x b) * run.φhat (b Ls.root) = run.psiHat p x := by
  have hclaim := claim run p hR x Ls.L le_rfl
  have hFree : ∀ b a : (∀ s, Bt run s), AgreeOut (Free Ls Ls.L) b a ↔ b Ls.root = a Ls.root := by
    intro b a
    constructor
    · intro h
      apply h
      simp only [Free, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_exists]
      intro _ j hj _; exact Ls.root_no_parent j hj
    · intro h s hs
      have : s = Ls.root := by
        by_contra hne
        apply hs
        obtain ⟨j, hj⟩ : ∃ j, par Ls s = some j := by
          cases h : par Ls s with
          | none => exact absurd ((par_eq_none Ls).1 h) hne
          | some j => exact ⟨j, rfl⟩
        simp only [Free, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨s.isLt, j, (par_eq_some Ls).1 hj, j.isLt⟩
      subst this; exact h
  have hfilt : Finset.univ.filter (fun k : Fin Ls.L => k.val < Ls.L) = Finset.univ := by
    ext k; simp
  let ext : (↥(run.R Ls.root) → Fin d) → (∀ s, Bt run s) := fun r s =>
    if h : s = Ls.root then cast (by rw [h]) r else fun _ => 0
  have hext : ∀ r, ext r Ls.root = r := fun r => by simp [ext]
  let zr : (↥(run.R Ls.root) → Fin d) → (Fin n → Fin d) := fun r q =>
    if h : q ∈ run.R Ls.root then r ⟨q, h⟩ else 0
  have hz : ∀ r, ∑ b : (∀ s, Bt run s), (if b Ls.root = r then ∏ s, Tn run p s x b else 0) =
      (run.Ucomp p)ᴴ x (zr r) := by
    intro r
    have := hclaim (ext r)
    simp only [hFree, hext, hfilt] at this
    rw [this, Uc_L]
    congr 1
    funext q
    rw [yy_L run hR x (ext r) q, hext]
  have lhs : ∑ b : (∀ s, Bt run s), (∏ s, Tn run p s x b) * run.φhat (b Ls.root) =
      ∑ r, run.φhat r * (run.Ucomp p)ᴴ x (zr r) := by
    have : ∀ b : (∀ s, Bt run s), (∏ s, Tn run p s x b) * run.φhat (b Ls.root) =
        ∑ r, (if b Ls.root = r then (∏ s, Tn run p s x b) * run.φhat r else 0) := by
      intro b; rw [Finset.sum_ite_eq]; simp
    rw [Finset.sum_congr rfl (fun b _ => this b), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [← hz r, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    split_ifs <;> simp [mul_comm]
  rw [lhs]
  unfold Run.psiHat
  simp only [Matrix.mulVec, dotProduct]
  have hinj : Set.InjOn zr (↑(Finset.univ : Finset (↥(run.R Ls.root) → Fin d))) := by
    intro r1 _ r2 _ h
    funext a
    have := congrFun h a.1
    simpa [zr, a.2] using this
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image zr)), Finset.sum_image hinj]
  · refine Finset.sum_congr rfl (fun r _ => ?_)
    have hcond : ∀ i, i ∉ run.R Ls.root → ((zr r i : Fin d) : ℕ) = 0 := by
      intro i hi; simp [zr, hi]
    have hfun : (fun a : ↥(run.R Ls.root) => zr r a.1) = r := by
      funext a; simp [zr, a.2]
    rw [if_pos hcond, hfun, mul_comm]
  · intro y _ hy
    rw [if_neg, mul_zero]
    intro hcond
    apply hy
    refine Finset.mem_image.2 ⟨fun a => y a.1, Finset.mem_univ _, ?_⟩
    funext q
    by_cases hq : q ∈ run.R Ls.root
    · simp [zr, hq]
    · simp only [zr, hq, dif_neg, not_false_eq_true]
      exact (Fin.ext (by rw [hcond q hq]; simp)).symm

end Claim

end

noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ}

/-! ### Reindexing the nodes of a TTN -/

theorem fin_cast_dep {m : ℕ} (b : Fin m → ℕ) (j : ∀ k, Fin (b k)) {a c : Fin m} (h : a = c)
    (h' : b a = b c) : Fin.cast h' (j a) = j c := by
  subst h; rfl

def reindexTTN {m m' d : ℕ} (D : TTN m n d) (e : Fin m ≃ Fin m') : TTN m' n d where
  parent k := (D.parent (e.symm k)).map e
  site v := e (D.site v)
  bond k := D.bond (e.symm k)
  tensor k xl jk jc := D.tensor (e.symm k)
    (fun v => xl ⟨v.1, by rw [v.2]; simp⟩) jk
    (fun c => Fin.cast (by simp) (jc ⟨e c.1, by simp [c.2]⟩))

theorem reindexTTN_state {m m' d : ℕ} (D : TTN m n d) (e : Fin m ≃ Fin m') :
    (reindexTTN D e).state = D.state := by
  funext x
  unfold TTN.state
  symm
  refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun k => Fin (D.bond k)) e) _ _ (fun j => ?_)
  rw [← Equiv.prod_comp e.symm]
  refine Finset.prod_congr rfl (fun k' _ => ?_)
  show _ = D.tensor (e.symm k') _ (j (e.symm k')) _
  congr 1
  funext c
  exact (fin_cast_dep D.bond j (by simp) _).symm

/-! ### The TTN built from a run -/

section Build
variable {Ls : LearningSequence n} {d : ℕ} [NeZero d]

theorem card_Bt (run : Run d n Ls) (s : Fin Ls.L) :
    Fintype.card (Bt run s) = d ^ (run.R s).card := by
  simp [Bt]

def eB (run : Run d n Ls) (s : Fin Ls.L) : Fin (d ^ (run.R s).card) ≃ Bt run s :=
  (Fintype.equivFinOfCardEq (card_Bt run s)).symm

def bloc (run : Run d n Ls) (s : Fin Ls.L) (jk : Fin (d ^ (run.R s).card))
    (jc : (c : {c // par Ls c = some s}) → Fin (d ^ (run.R c.1).card)) : ∀ s', Bt run s' :=
  fun s' => if h : s' = s then eB run s' (Fin.cast (by rw [h]) jk)
    else if h2 : par Ls s' = some s then eB run s' (jc ⟨s', h2⟩) else fun _ => 0

def xext (s : Fin Ls.L) (xl : {v // home Ls v = s} → Fin d) : Fin n → Fin d :=
  fun v => if h : home Ls v = s then xl ⟨v, h⟩ else 0

def phiF (run : Run d n Ls) (s : Fin Ls.L) (jk : Fin (d ^ (run.R s).card)) : ℂ :=
  if h : s = Ls.root then run.φhat (eB run Ls.root (Fin.cast (by rw [h]) jk)) else 1

def D0 (run : Run d n Ls) (p : Fin Ls.L → ℕ) : TTN Ls.L n d where
  parent := par Ls
  site := home Ls
  bond s := d ^ (run.R s).card
  tensor s xl jk jc := Tn run p s (xext s xl) (bloc run s jk jc) * phiF run s jk

theorem D0_state (run : Run d n Ls) (p : Fin Ls.L → ℕ) (hR : ∀ j, run.R j ⊆ Mset Ls run.R j) :
    (D0 run p).state = run.psiHat p := by
  funext x
  rw [← state_eq run p hR x]
  unfold TTN.state
  refine Fintype.sum_equiv (Equiv.piCongrRight (eB run)) _ _ (fun j => ?_)
  simp only [Equiv.piCongrRight_apply]
  show ∏ s, (Tn run p s (xext s (fun v => x v.1)) (bloc run s (j s) (fun c => j c.1)) *
    phiF run s (j s)) = _
  rw [Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_congr rfl (fun s _ => ?_)
    apply Tn_congr
    · intro q hq; simp [xext, (home_iff Ls q s).2 hq]
    · simp [bloc]
    · intro c hc
      have hne : c ≠ s := fun h => not_mem_I_self s (h ▸ hc)
      have hp : par Ls c = some s := (par_eq_some Ls).2 hc
      simp [bloc, hne, hp]
  · rw [Finset.prod_eq_single Ls.root]
    · simp [phiF]
    · intro s _ hs; simp [phiF, hs]
    · simp

theorem card_R_eq (run : Run d n Ls) (p Λ : Fin Ls.L → ℕ) (hv : run.IsValid p Λ) (i : Fin Ls.L) :
    (run.R i).card = min (Mset Ls run.R i).card (p i) := by
  by_cases h : (Mset Ls run.R i).card ≤ p i
  · rw [hv.1 i h, min_eq_left h]
  · rw [(hv.2.1 i (by omega)).2.1, min_eq_right (by omega)]

end Build

theorem pow_pP_le {Ls : LearningSequence n} {d : ℕ} {G : SimpleGraph (Fin n)} {χ : ℕ} {ε ϑ : ℝ}
    (hd : 2 ≤ d) (hχ : 1 ≤ χ) (hε : 0 < ε) (hϑ : 0 < ϑ) (i : Fin Ls.L) :
    d ^ pP d G χ Ls ε ϑ i ≤ d * ⌈1024 * (Ls.L : ℝ) ^ 2 * rr G χ Ls i / min ε ϑ ^ 2⌉₊ := by
  have hm : 0 < min ε ϑ := lt_min hε hϑ
  have hL : (0:ℝ) < Ls.L := by exact_mod_cast Ls.L_pos
  have hrr : 1 ≤ rr G χ Ls i := Nat.one_le_pow _ _ hχ
  have hrr' : (0:ℝ) < rr G χ Ls i := by exact_mod_cast hrr
  have hΛ : LambdaP G χ Ls ε ϑ i = ⌈1024 * (Ls.L : ℝ) ^ 2 * rr G χ Ls i / min ε ϑ ^ 2⌉₊ := by
    unfold LambdaP alphaP
    congr 1
    field_simp
    ring
  have hpos : 1 ≤ LambdaP G χ Ls ε ϑ i := by
    rw [hΛ, Nat.one_le_ceil_iff]; positivity
  rw [← hΛ]
  unfold pP
  rcases le_or_gt (Nat.clog d (LambdaP G χ Ls ε ϑ i)) 1 with h | h
  · rw [max_eq_left h, pow_one]; simpa using Nat.mul_le_mul_left d hpos
  · rw [max_eq_right h.le]
    have h1 : 1 < LambdaP G χ Ls ε ϑ i := by
      by_contra hc
      rw [Nat.clog_of_right_le_one (by omega)] at h; omega
    have h2 := Nat.pow_pred_clog_lt_self (by omega : 1 < d) h1
    have hc : (Nat.clog d (LambdaP G χ Ls ε ϑ i)).pred + 1 = Nat.clog d (LambdaP G χ Ls ε ϑ i) :=
      Nat.succ_pred_eq_of_pos (by omega)
    calc d ^ Nat.clog d (LambdaP G χ Ls ε ϑ i)
        = d * d ^ (Nat.clog d (LambdaP G χ Ls ε ϑ i)).pred := by rw [← pow_succ', hc]
      _ ≤ d * LambdaP G χ Ls ε ϑ i := Nat.mul_le_mul_left d h2.le

/-! ### Rooted-subtree sequences of a tree -/

section TreeSeq
variable {T : SimpleGraph (Fin n)} {ℓ : Fin n} {Ls : LearningSequence n}

theorem cut_elem (hT : T.IsTree) (σ : Fin Ls.L ≃ Fin n)
    (hσ : ∀ k : Fin Ls.L, Ls.F k = {σ k} ∧
      (∀ u, u ∈ Ls.S k ↔ T.dist ℓ u = T.dist ℓ (σ k) + T.dist (σ k) u) ∧
      ∀ j, j ∈ Ls.I k ↔ (T.Adj (σ k) (σ j) ∧ T.dist ℓ (σ j) = T.dist ℓ (σ k) + 1))
    (i : Fin Ls.L) (e : T.edgeSet) (he : e ∈ cut T (Ls.S i)) :
    ∃ b, i ∈ Ls.I b ∧ e.1 = s(σ i, σ b) := by
  unfold cut at he
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
  obtain ⟨u, hu, w, hw, he1⟩ := he
  have hadj : T.Adj u w := by rw [← SimpleGraph.mem_edgeSet, ← he1]; exact e.2
  have hmemS : ∀ z, z ∈ Ls.S i ↔ desc Ls (σ.symm z) i := by
    intro z; rw [mem_S]; constructor
    · rintro ⟨k, hk, hz⟩
      rw [(hσ k).1, Finset.mem_singleton] at hz; subst hz; simpa using hk
    · intro h; exact ⟨σ.symm z, h, by rw [(hσ _).1]; simp⟩
  have hI : ∀ a b, a ∈ Ls.I b ↔ (T.Adj (σ b) (σ a) ∧ T.dist ℓ (σ a) = T.dist ℓ (σ b) + 1) :=
    fun a b => (hσ b).2.2 a
  rw [hmemS] at hu hw
  rcases hT.dist_eq_dist_add_one_of_adj ℓ hadj with h | h
  · have hab : σ.symm u ∈ Ls.I (σ.symm w) :=
      (hI _ _).2 ⟨by simpa using hadj.symm, by simpa using h⟩
    rcases Relation.ReflTransGen.cases_head hu with h0 | ⟨c, hac, hci⟩
    · refine ⟨σ.symm w, h0 ▸ hab, ?_⟩
      rw [he1, ← h0]; simp
    · exfalso; apply hw
      have := parent_eq Ls hac hab; subst this; exact hci
  · exfalso; apply hw
    have hba : σ.symm w ∈ Ls.I (σ.symm u) := (hI _ _).2 ⟨by simpa using hadj, by simpa using h⟩
    exact Relation.ReflTransGen.head hba hu

theorem cut_card_le (hT : T.IsTree) (σ : Fin Ls.L ≃ Fin n)
    (hσ : ∀ k : Fin Ls.L, Ls.F k = {σ k} ∧
      (∀ u, u ∈ Ls.S k ↔ T.dist ℓ u = T.dist ℓ (σ k) + T.dist (σ k) u) ∧
      ∀ j, j ∈ Ls.I k ↔ (T.Adj (σ k) (σ j) ∧ T.dist ℓ (σ j) = T.dist ℓ (σ k) + 1))
    (i : Fin Ls.L) : (cut T (Ls.S i)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro e1 h1 e2 h2
  obtain ⟨b1, hb1, he1⟩ := cut_elem hT σ hσ i e1 h1
  obtain ⟨b2, hb2, he2⟩ := cut_elem hT σ hσ i e2 h2
  have := parent_eq Ls hb1 hb2; subst this
  exact Subtype.ext (he1.trans he2.symm)

theorem rr_le (hT : T.IsTree) (σ : Fin Ls.L ≃ Fin n)
    (hσ : ∀ k : Fin Ls.L, Ls.F k = {σ k} ∧
      (∀ u, u ∈ Ls.S k ↔ T.dist ℓ u = T.dist ℓ (σ k) + T.dist (σ k) u) ∧
      ∀ j, j ∈ Ls.I k ↔ (T.Adj (σ k) (σ j) ∧ T.dist ℓ (σ j) = T.dist ℓ (σ k) + 1))
    {χ : ℕ} (hχ : 1 ≤ χ) (i : Fin Ls.L) : rr T χ Ls i ≤ χ := by
  unfold rr
  calc χ ^ (cut T (Ls.S i)).card ≤ χ ^ 1 := Nat.pow_le_pow_right hχ (cut_card_le hT σ hσ i)
    _ = χ := pow_one χ

end TreeSeq

/-! ### Closer neighbours in a tree -/

section Closer
variable {T : SimpleGraph (Fin n)}

theorem closer_exists (hT : T.IsTree) (ℓ v : Fin n) (hv : v ≠ ℓ) :
    ∃ w, T.Adj v w ∧ T.dist ℓ w + 1 = T.dist ℓ v := by
  obtain ⟨p, hp⟩ := hT.isConnected.exists_walk_length_eq_dist v ℓ
  have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hv
  refine ⟨p.snd, p.adj_snd hnil, ?_⟩
  have h1 := p.length_tail_add_one hnil
  have h2 : T.dist p.snd ℓ ≤ p.tail.length := SimpleGraph.dist_le _
  rw [SimpleGraph.dist_comm] at h2
  have h3 : T.dist v ℓ = T.dist ℓ v := SimpleGraph.dist_comm
  rcases hT.dist_eq_dist_add_one_of_adj ℓ (p.adj_snd hnil) with h | h <;> omega

theorem closer_unique (hT : T.IsTree) (ℓ u w w' : Fin n) (h : T.Adj w u) (h' : T.Adj w' u)
    (hw : T.dist ℓ w + 1 = T.dist ℓ u) (hw' : T.dist ℓ w' + 1 = T.dist ℓ u) : w = w' := by
  have key : ∀ z (hz : T.Adj z u), T.dist ℓ z + 1 = T.dist ℓ u →
      ∃ p : T.Walk ℓ z, (p.concat hz).IsPath := by
    intro z hz hd
    obtain ⟨p, hp, hl⟩ := (hT.isConnected.preconnected ℓ z).exists_path_of_dist
    refine ⟨p, hp.concat ?_ hz⟩
    intro hu
    have h1 := SimpleGraph.dist_le (p.takeUntil u hu)
    have h2 := p.length_takeUntil_le_length hu
    omega
  obtain ⟨p, hp⟩ := key w h hw
  obtain ⟨q, hq⟩ := key w' h' hw'
  have heq : p.concat h = q.concat h' := (hT.existsUnique_path ℓ u).unique hp hq
  obtain ⟨hvv, _⟩ := SimpleGraph.Walk.concat_inj heq
  exact hvv

def zparent (hT : T.IsTree) (ℓ : Fin n) : Fin n → Option (Fin n) := fun v =>
  if h : v = ℓ then none else some (closer_exists hT ℓ v h).choose

theorem zpar_spec (hT : T.IsTree) (ℓ u v : Fin n) (h : zparent hT ℓ u = some v) :
    T.Adj u v ∧ T.dist ℓ v + 1 = T.dist ℓ u := by
  unfold zparent at h
  split_ifs at h with hu
  simp only [Option.some.injEq] at h
  subst h
  exact (closer_exists hT ℓ u hu).choose_spec

theorem zpar_of (hT : T.IsTree) (ℓ u v : Fin n) (hadj : T.Adj u v)
    (hd : T.dist ℓ v + 1 = T.dist ℓ u) : zparent hT ℓ u = some v := by
  have hu : u ≠ ℓ := by rintro rfl; simp at hd
  unfold zparent; rw [dif_neg hu]
  have hs := (closer_exists hT ℓ u hu).choose_spec
  rw [closer_unique hT ℓ u _ v hs.1.symm hadj.symm hs.2 hd]

def Z (hT : T.IsTree) (ℓ : Fin n) (d : ℕ) : TTN n n d where
  parent := zparent hT ℓ
  site v := v
  bond _ := 1
  tensor _ xl _ _ := if ∀ v, (xl v : ℕ) = 0 then 1 else 0

end Closer

end

end AgnosticTNS.TtnAux

namespace AgnosticTNS.TtnFin
open AgnosticTNS.TtnAux

theorem Z_state {n d : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (ℓ : Fin n) :
    (Z hT ℓ d).state = fun x => if ∀ v, (x v : ℕ) = 0 then 1 else 0 := by
  funext x
  unfold TTN.state
  show ∑ j : (k : Fin n) → Fin 1, ∏ k : Fin n,
    (if ∀ v : {v // v = k}, (x v.1 : ℕ) = 0 then (1:ℂ) else 0) = _
  rw [Fintype.sum_unique]
  by_cases h : ∀ v, (x v : ℕ) = 0
  · rw [if_pos h]; apply Finset.prod_eq_one; intro k _
    rw [if_pos (fun (v : {v // v = k}) => h v.1)]
  · rw [if_neg h]; push Not at h; obtain ⟨v, hv⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    rw [if_neg]; intro hall; exact hv (hall ⟨v, rfl⟩)

theorem conj4 : ∀ {n d : ℕ} (T : SimpleGraph (Fin n)), 1 ≤ n → 2 ≤ d → T.IsTree →
      ∃ D : TTN n n d, D.IsOn T ∧ (∀ v, D.bond v = 1) ∧
        D.state = fun x => if ∀ v, (x v : ℕ) = 0 then 1 else 0 := by
  intro n d T hn _ hT
  let ℓ : Fin n := ⟨0, hn⟩
  refine ⟨Z hT ℓ d, ?_, fun v => rfl, Z_state hT ℓ⟩
  unfold TTN.IsOn
  refine ⟨fun v => rfl, ?_, ?_⟩
  · intro u v
    show T.Adj u v ↔ (zparent hT ℓ u = some v ∨ zparent hT ℓ v = some u)
    constructor
    · intro hadj
      rcases hT.dist_eq_dist_add_one_of_adj ℓ hadj with h | h
      · exact Or.inl (zpar_of hT ℓ u v hadj h.symm)
      · exact Or.inr (zpar_of hT ℓ v u hadj.symm h.symm)
    · rintro (h | h)
      · exact (zpar_spec hT ℓ u v h).1
      · exact (zpar_spec hT ℓ v u h).1.symm
  · refine ⟨ℓ, ?_, ?_⟩
    · show zparent hT ℓ ℓ = none
      unfold zparent; rw [dif_pos rfl]
    · intro k hk
      change zparent hT ℓ k = none at hk
      by_contra hne
      unfold zparent at hk; rw [dif_neg hne] at hk; exact Option.some_ne_none _ hk

theorem conj1 : ∀ {n d : ℕ} (G : SimpleGraph (Fin n)) (χ : ℕ) (Ls : LearningSequence n) (ε ϑ : ℝ)
        (run : Run d n Ls),
      1 ≤ n → 2 ≤ d → 1 ≤ χ → 0 < ε → ε ≤ 1 → 0 < ϑ → ϑ ≤ 1 →
      run.IsValid (pP d G χ Ls ε ϑ) (LambdaP G χ Ls ε ϑ) →
      (∀ i, (run.R i).card = min (Mset Ls run.R i).card (pP d G χ Ls ε ϑ i)) ∧
      (∃ D : TTN Ls.L n d, (∀ v i, D.site v = i ↔ v ∈ Ls.F i) ∧
        (∀ i j, D.parent i = some j ↔ i ∈ Ls.I j) ∧
        (∀ i, i ≠ Ls.root → D.bond i = d ^ (run.R i).card) ∧
        D.state = run.psiHat (pP d G χ Ls ε ϑ)) ∧
      ∀ i, i ≠ Ls.root → d ^ (run.R i).card ≤ d ^ pP d G χ Ls ε ϑ i ∧
        d ^ pP d G χ Ls ε ϑ i ≤ d * ⌈1024 * (Ls.L : ℝ) ^ 2 * rr G χ Ls i / min ε ϑ ^ 2⌉₊ := by
  intro n d G χ Ls ε ϑ run _ hd hχ hε _ hϑ _ hv
  have : NeZero d := ⟨by omega⟩
  have hR := R_sub_M_of_valid run _ _ hv
  refine ⟨card_R_eq run _ _ hv, ⟨D0 run (pP d G χ Ls ε ϑ), fun v i => home_iff Ls v i,
    fun i j => par_eq_some Ls, fun i _ => rfl, D0_state run _ hR⟩,
    fun i _ => ⟨?_, pow_pP_le hd hχ hε hϑ i⟩⟩
  apply Nat.pow_le_pow_right (by omega)
  rw [card_R_eq run _ _ hv]; exact min_le_right _ _

theorem conj3 : ∀ {n d : ℕ} (T : SimpleGraph (Fin n)) (χ : ℕ) (ℓ : Fin n) (Ls : LearningSequence n)
        (ε ϑ : ℝ) (run : Run d n Ls),
      1 ≤ n → 2 ≤ d → 1 ≤ χ → 0 < ε → ε ≤ 1 → 0 < ϑ → ϑ ≤ 1 → T.IsTree →
      IsRootedSubtreeSeq T ℓ Ls → run.IsValid (pP d T χ Ls ε ϑ) (LambdaP T χ Ls ε ϑ) →
      ∃ D : TTN n n d, D.IsOn T ∧
        (∀ v, D.parent v ≠ none → D.bond v ≤ d * ⌈1024 * (n : ℝ) ^ 2 * χ / min ε ϑ ^ 2⌉₊) ∧
        D.state = run.psiHat (pP d T χ Ls ε ϑ) := by
  intro n d T χ ℓ Ls ε ϑ run _ hd hχ hε _ hϑ _ hT hseq hv
  have : NeZero d := ⟨by omega⟩
  have hR := R_sub_M_of_valid run _ _ hv
  obtain ⟨σ, hσ⟩ := hseq
  have hLn : Ls.L = n := by simpa using Fintype.card_congr σ
  have hhome : ∀ v, home Ls v = σ.symm v := fun v => home_eq Ls (by rw [(hσ _).1]; simp)
  have hpar : ∀ u v, (reindexTTN (D0 run (pP d T χ Ls ε ϑ)) σ).parent u = some v ↔
      (T.Adj v u ∧ T.dist ℓ u = T.dist ℓ v + 1) := by
    intro u v
    have h1 : (reindexTTN (D0 run (pP d T χ Ls ε ϑ)) σ).parent u = some v ↔
        par Ls (σ.symm u) = some (σ.symm v) := by
      show (par Ls (σ.symm u)).map σ = some v ↔ _
      cases par Ls (σ.symm u) <;> simp [Equiv.eq_symm_apply]
    rw [h1, par_eq_some, (hσ _).2.2]; simp
  refine ⟨reindexTTN (D0 run (pP d T χ Ls ε ϑ)) σ, ?_, ?_, ?_⟩
  · unfold TTN.IsOn
    refine ⟨fun v => ?_, fun u v => ?_, ?_⟩
    · show σ (home Ls v) = v
      rw [hhome]; simp
    · rw [hpar, hpar]
      constructor
      · intro hadj
        rcases hT.dist_eq_dist_add_one_of_adj ℓ hadj with h | h
        · exact Or.inl ⟨hadj.symm, h⟩
        · exact Or.inr ⟨hadj, h⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact h.symm
        · exact h
    · refine ⟨σ Ls.root, ?_, ?_⟩
      · show (par Ls (σ.symm (σ Ls.root))).map σ = none
        simp [(par_eq_none Ls).2 rfl]
      · intro k hk
        change (par Ls (σ.symm k)).map σ = none at hk
        have : par Ls (σ.symm k) = none := by
          cases h : par Ls (σ.symm k) <;> simp_all
        rw [par_eq_none] at this
        rw [← this]; simp
  · intro v hv0
    have hi : σ.symm v ≠ Ls.root := by
      intro h; apply hv0
      show (par Ls (σ.symm v)).map σ = none
      rw [h, (par_eq_none Ls).2 rfl]; rfl
    show d ^ (run.R (σ.symm v)).card ≤ _
    calc d ^ (run.R (σ.symm v)).card ≤ d ^ pP d T χ Ls ε ϑ (σ.symm v) := by
          apply Nat.pow_le_pow_right (by omega)
          rw [card_R_eq run _ _ hv]; exact min_le_right _ _
      _ ≤ d * ⌈1024 * (Ls.L : ℝ) ^ 2 * rr T χ Ls (σ.symm v) / min ε ϑ ^ 2⌉₊ :=
          pow_pP_le hd hχ hε hϑ _
      _ ≤ _ := by
          apply Nat.mul_le_mul_left
          apply Nat.ceil_mono
          have hcast : (Ls.L : ℝ) = n := by exact_mod_cast hLn
          rw [hcast]
          have : ((rr T χ Ls (σ.symm v) : ℕ) : ℝ) ≤ (χ : ℝ) := by
            exact_mod_cast rr_le hT σ hσ hχ _
          gcongr
  · rw [reindexTTN_state, D0_state run _ hR]

end AgnosticTNS.TtnFin

open AgnosticTNS

theorem solution :
    (∀ {n d : ℕ} (G : SimpleGraph (Fin n)) (χ : ℕ) (Ls : LearningSequence n) (ε ϑ : ℝ)
        (run : Run d n Ls),
      1 ≤ n → 2 ≤ d → 1 ≤ χ → 0 < ε → ε ≤ 1 → 0 < ϑ → ϑ ≤ 1 →
      run.IsValid (pP d G χ Ls ε ϑ) (LambdaP G χ Ls ε ϑ) →
      (∀ i, (run.R i).card = min (Mset Ls run.R i).card (pP d G χ Ls ε ϑ i)) ∧
      (∃ D : TTN Ls.L n d, (∀ v i, D.site v = i ↔ v ∈ Ls.F i) ∧
        (∀ i j, D.parent i = some j ↔ i ∈ Ls.I j) ∧
        (∀ i, i ≠ Ls.root → D.bond i = d ^ (run.R i).card) ∧
        D.state = run.psiHat (pP d G χ Ls ε ϑ)) ∧
      ∀ i, i ≠ Ls.root → d ^ (run.R i).card ≤ d ^ pP d G χ Ls ε ϑ i ∧
        d ^ pP d G χ Ls ε ϑ i ≤ d * ⌈1024 * (Ls.L : ℝ) ^ 2 * rr G χ Ls i / min ε ϑ ^ 2⌉₊) ∧
    (∀ {n d : ℕ} (T : SimpleGraph (Fin n)) (χ : ℕ) (ℓ : Fin n) (Ls : LearningSequence n)
        (ε ϑ : ℝ) (run : Run d n Ls),
      1 ≤ n → 2 ≤ d → 1 ≤ χ → 0 < ε → ε ≤ 1 → 0 < ϑ → ϑ ≤ 1 → T.IsTree →
      IsRootedSubtreeSeq T ℓ Ls → run.IsValid (pP d T χ Ls ε ϑ) (LambdaP T χ Ls ε ϑ) →
      ∃ D : TTN n n d, D.IsOn T ∧
        (∀ v, D.parent v ≠ none → D.bond v ≤ d * ⌈1024 * (n : ℝ) ^ 2 * χ / min ε ϑ ^ 2⌉₊) ∧
        D.state = run.psiHat (pP d T χ Ls ε ϑ)) ∧
    ∀ {n d : ℕ} (T : SimpleGraph (Fin n)), 1 ≤ n → 2 ≤ d → T.IsTree →
      ∃ D : TTN n n d, D.IsOn T ∧ (∀ v, D.bond v = 1) ∧
        D.state = fun x => if ∀ v, (x v : ℕ) = 0 then 1 else 0 :=
  ⟨AgnosticTNS.TtnFin.conj1, AgnosticTNS.TtnFin.conj3, AgnosticTNS.TtnFin.conj4⟩
