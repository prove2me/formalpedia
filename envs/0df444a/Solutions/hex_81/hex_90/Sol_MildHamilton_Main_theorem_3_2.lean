-- Prove2me | solution 1 for MildHamilton.Main.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:15:00.107639+00:00
-- url     : https://prove2.me/submissions/e78924b9-a3d7-40d1-93ae-d87d527aa859

import Mathlib
import Definitions.hex_6f.hex_36.Def_MildHamilton_Main_Hypergraph

open MildHamilton.Main

namespace MHx_HX

open Classical Finset

variable {A B : Type*}

noncomputable def blk (D : Finset A) (m : A → Finset B) (y : A × Finset B) : Finset A :=
  D.filter (fun a => ¬ Disjoint (m a) y.2)

lemma mem_blk {D : Finset A} {m : A → Finset B} {y : A × Finset B} {a : A} :
    a ∈ blk D m y ↔ a ∈ D ∧ ¬ Disjoint (m a) y.2 := by
  unfold blk; exact Finset.mem_filter

def MatchOn (E : Finset (A × Finset B)) (D : Finset A) (m : A → Finset B) : Prop :=
  (∀ a ∈ D, (a, m a) ∈ E) ∧ ∀ a ∈ D, ∀ a' ∈ D, a ≠ a' → Disjoint (m a) (m a')

structure Valid (E : Finset (A × Finset B)) (D : Finset A) (a0 : A) (m : A → Finset B)
    (x : ℕ → A × Finset B) (t : ℕ) : Prop where
  m_mem : ∀ a ∈ D, (a, m a) ∈ E
  m_disj : ∀ a ∈ D, ∀ a' ∈ D, a ≠ a' → Disjoint (m a) (m a')
  t_le : t ≤ D.card + 1
  x_mem : ∀ i < t, x i ∈ E
  x_disj : ∀ l i, l < i → i < t → Disjoint (x i).2 (x l).2
  x_blk : ∀ l i, l < i → i < t → ∀ a ∈ blk D m (x l), Disjoint (x i).2 (m a)
  x_root : ∀ i < t, (x i).1 = a0 ∨ ∃ l < i, (x i).1 ∈ blk D m (x l)
  x_ne : ∀ i, i + 1 < t → (blk D m (x i)).Nonempty

variable {E : Finset (A × Finset B)} {D : Finset A} {a0 : A} {m : A → Finset B}
  {x : ℕ → A × Finset B} {t : ℕ}

lemma blk_disj (V : Valid E D a0 m x t) {l i : ℕ} (hli : l < i) (hit : i < t) :
    Disjoint (blk D m (x l)) (blk D m (x i)) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  rw [mem_blk] at hb
  exact hb.2 (V.x_blk l i hli hit a ha).symm

noncomputable def BA (D : Finset A) (m : A → Finset B) (x : ℕ → A × Finset B) (t : ℕ) :
    Finset A := (range t).biUnion (fun i => blk D m (x i))

noncomputable def XU (x : ℕ → A × Finset B) (t : ℕ) : Finset B :=
  (range t).biUnion (fun i => (x i).2)

noncomputable def WW (D : Finset A) (m : A → Finset B) (x : ℕ → A × Finset B) (t : ℕ) :
    Finset B := XU x t ∪ (BA D m x t).biUnion m

lemma BA_sub : BA D m x t ⊆ D :=
  biUnion_subset.2 (fun _ _ => filter_subset _ _)

lemma card_BA (V : Valid E D a0 m x t) (hall : ∀ i < t, (blk D m (x i)).Nonempty) :
    t ≤ (BA D m x t).card := by
  unfold BA
  rw [card_biUnion]
  · calc t = ∑ i ∈ range t, 1 := by simp
      _ ≤ _ := sum_le_sum (fun i hi => card_pos.2 (hall i (mem_range.1 hi)))
  · intro l hl i hi hne
    simp only [coe_range, Set.mem_Iio] at hl hi
    rcases lt_or_gt_of_ne hne with h | h
    · exact blk_disj V h hi
    · exact (blk_disj V h hl).symm

lemma WW_card {r : ℕ} (hedge : ∀ e ∈ E, e.2.card + 1 ≤ r) (V : Valid E D a0 m x t) :
    (WW D m x t).card + t + 2 * (BA D m x t).card ≤ r * t + r * (BA D m x t).card := by
  have hsub : WW D m x t ⊆ XU x t ∪ (BA D m x t).biUnion (fun a => m a \ XU x t) := by
    intro b hb
    unfold WW at hb
    rcases mem_union.1 hb with h | h
    · exact mem_union_left _ h
    · by_cases hX : b ∈ XU x t
      · exact mem_union_left _ hX
      · apply mem_union_right
        obtain ⟨a, ha, hba⟩ := mem_biUnion.1 h
        exact mem_biUnion.2 ⟨a, ha, mem_sdiff.2 ⟨hba, hX⟩⟩
  have h1 : (WW D m x t).card ≤ (XU x t).card + ∑ a ∈ BA D m x t, (m a \ XU x t).card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have h2 : (XU x t).card ≤ ∑ i ∈ range t, (x i).2.card := card_biUnion_le
  have h3 : ∑ i ∈ range t, ((x i).2.card + 1) ≤ ∑ i ∈ range t, r :=
    sum_le_sum (fun i hi => hedge _ (V.x_mem i (mem_range.1 hi)))
  have h4 : ∑ a ∈ BA D m x t, ((m a \ XU x t).card + 2) ≤ ∑ a ∈ BA D m x t, r := by
    apply sum_le_sum
    intro a ha
    obtain ⟨i, hi, hai⟩ := mem_biUnion.1 ha
    rw [mem_blk] at hai
    have hE := hedge _ (V.m_mem a hai.1)
    dsimp only at hE
    obtain ⟨b, hb1, hb2⟩ := not_disjoint_iff.1 hai.2
    have : (m a \ XU x t).card < (m a).card := by
      apply card_lt_card
      rw [ssubset_iff_of_subset sdiff_subset]
      exact ⟨b, hb1, fun h => (mem_sdiff.1 h).2 (mem_biUnion.2 ⟨i, hi, hb2⟩)⟩
    omega
  simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul] at h3 h4
  nlinarith

lemma exists_ext {H : BipartiteHypergraph A B} {r : ℕ} (hr : 2 ≤ r)
    (hedge : ∀ e ∈ H.edges, e.2.card + 1 ≤ r)
    (hτ : ∀ S : Finset A, TauGreaterThan (H.link S) ((2 * (r : ℤ) - 3) * ((S.card : ℤ) - 1)))
    (ha0 : a0 ∉ D) (V : Valid H.edges D a0 m x t) (hall : ∀ i < t, (blk D m (x i)).Nonempty) :
    ∃ e ∈ H.edges, (e.1 = a0 ∨ ∃ l < t, e.1 ∈ blk D m (x l)) ∧ Disjoint e.2 (WW D m x t) := by
  have hS : (insert a0 (BA D m x t)).card = (BA D m x t).card + 1 :=
    card_insert_of_notMem (fun h => ha0 (BA_sub h))
  have hc := WW_card hedge V
  have ht := card_BA V hall
  have hW : ((WW D m x t).card : ℤ) ≤
      (2 * (r : ℤ) - 3) * (((insert a0 (BA D m x t)).card : ℤ) - 1) := by
    rw [hS]
    have hc' : ((WW D m x t).card : ℤ) + t + 2 * (BA D m x t).card ≤
        r * t + r * (BA D m x t).card := by exact_mod_cast hc
    have ht' : (t : ℤ) ≤ (BA D m x t).card := by exact_mod_cast ht
    have hr' : (2 : ℤ) ≤ r := by exact_mod_cast hr
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left ht' (by linarith : (0 : ℤ) ≤ r - 1)]
  have h := hτ _ _ hW
  unfold IsVertexCover at h
  push Not at h
  obtain ⟨f, hf, hdisj⟩ := h
  unfold BipartiteHypergraph.link at hf
  obtain ⟨e, he, rfl⟩ := mem_image.1 hf
  rw [mem_filter] at he
  refine ⟨e, he.1, ?_, hdisj⟩
  rcases mem_insert.1 he.2 with h | h
  · exact Or.inl h
  · obtain ⟨l, hl, h⟩ := mem_biUnion.1 h
    exact Or.inr ⟨l, mem_range.1 hl, h⟩

def extx (x : ℕ → A × Finset B) (t : ℕ) (e : A × Finset B) : ℕ → A × Finset B :=
  fun i => if i = t then e else x i

lemma extx_lt {i : ℕ} (e : A × Finset B) (h : i < t) : extx x t e i = x i :=
  if_neg (Nat.ne_of_lt h)

lemma extx_self (e : A × Finset B) : extx x t e t = e := if_pos rfl

lemma ext_valid (V : Valid E D a0 m x t) {e : A × Finset B} (he : e ∈ E)
    (hroot : e.1 = a0 ∨ ∃ l < t, e.1 ∈ blk D m (x l)) (hW : Disjoint e.2 (WW D m x t))
    (hall : ∀ i < t, (blk D m (x i)).Nonempty) (htD : t ≤ D.card) :
    Valid E D a0 m (extx x t e) (t + 1) where
  m_mem := V.m_mem
  m_disj := V.m_disj
  t_le := by omega
  x_mem := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · rw [extx_lt e h]; exact V.x_mem i h
    · rw [extx_self]; exact he
  x_disj := by
    intro l i hli hi
    have hl : l < t := by omega
    rw [extx_lt e hl]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · rw [extx_lt e h]; exact V.x_disj l i hli h
    · rw [extx_self]
      exact hW.mono_right (subset_union_left.trans' (subset_biUnion_of_mem (fun i => (x i).2)
        (mem_range.2 hl)))
  x_blk := by
    intro l i hli hi a ha
    have hl : l < t := by omega
    rw [extx_lt e hl] at ha
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · rw [extx_lt e h]; exact V.x_blk l i hli h a ha
    · rw [extx_self]
      have haBA : a ∈ BA D m x i := mem_biUnion.2 ⟨l, mem_range.2 hl, ha⟩
      exact hW.mono_right (subset_union_right.trans' (subset_biUnion_of_mem m haBA))
  x_root := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · rw [extx_lt e h]
      rcases V.x_root i h with h' | ⟨l, hl, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨l, hl, by rw [extx_lt e (hl.trans h)]; exact h'⟩
    · rw [extx_self]
      rcases hroot with h' | ⟨l, hl, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨l, hl, by rw [extx_lt e hl]; exact h'⟩
  x_ne := by
    intro i hi
    have h : i < t := by omega
    rw [extx_lt e h]; exact hall i h

lemma swap_valid {k : ℕ} (V : Valid E D a0 m x (k + 1)) (hk : ∀ a ∈ D, Disjoint (m a) (x k).2)
    {j : ℕ} (hjk : j < k) (hj : (x k).1 ∈ blk D m (x j)) :
    Valid E D a0 (Function.update m (x k).1 (x k).2) x (j + 1) ∧
    ∀ l < k, blk D (Function.update m (x k).1 (x k).2) (x l) = (blk D m (x l)).erase (x k).1 := by
  set m' := Function.update m (x k).1 (x k).2 with hm'
  have hupd : ∀ a, m' a = if a = (x k).1 then (x k).2 else m a :=
    fun a => Function.update_apply m (x k).1 (x k).2 a
  have hjD : (x k).1 ∈ D := (mem_blk.1 hj).1
  have hbu : ∀ l < k, blk D m' (x l) = (blk D m (x l)).erase (x k).1 := by
    intro l hl
    ext a
    rw [mem_blk, mem_erase, mem_blk, hupd]
    by_cases h : a = (x k).1
    · subst h
      simp only [if_true, ne_eq, not_true_eq_false, false_and, iff_false, not_and, not_not]
      intro _
      exact V.x_disj l k hl (Nat.lt_succ_self k)
    · simp only [h, if_false, ne_eq, not_false_eq_true, true_and]
  have hbj : ∀ l < j, blk D m' (x l) = blk D m (x l) := by
    intro l hl
    rw [hbu l (hl.trans hjk)]
    apply erase_eq_of_notMem
    intro h
    exact disjoint_left.1 (blk_disj V hl (by omega)) h hj
  refine ⟨?_, hbu⟩
  exact {
    m_mem := by
      intro a ha
      rw [hupd]
      by_cases h : a = (x k).1
      · subst h; simp only [if_true]; exact V.x_mem k (Nat.lt_succ_self k)
      · simp only [h, if_false]; exact V.m_mem a ha
    m_disj := by
      intro a ha a' ha' hne
      rw [hupd, hupd]
      by_cases h : a = (x k).1
      · have h' : a' ≠ (x k).1 := fun h' => hne (h.trans h'.symm)
        simp only [h, if_true, h', if_false]
        exact (hk a' ha').symm
      · by_cases h' : a' = (x k).1
        · simp only [h, if_false, h', if_true]
          exact hk a ha
        · simp only [h, if_false, h']
          exact V.m_disj a ha a' ha' hne
    t_le := by have := V.t_le; omega
    x_mem := fun i hi => V.x_mem i (by omega)
    x_disj := fun l i hli hi => V.x_disj l i hli (by omega)
    x_blk := by
      intro l i hli hi a ha
      rw [hbu l (by omega), mem_erase] at ha
      rw [hupd, if_neg ha.1]
      exact V.x_blk l i hli (by omega) a ha.2
    x_root := by
      intro i hi
      rcases V.x_root i (by omega) with h | ⟨l, hl, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨l, hl, by rw [hbj l (by omega)]; exact h⟩
    x_ne := by
      intro i hi
      rw [hbj i (by omega)]
      exact V.x_ne i (by omega) }

noncomputable def pot (D : Finset A) (m : A → Finset B) (x : ℕ → A × Finset B) (t : ℕ) :
    Fin (D.card + 1) → ℕ :=
  fun i => if (i : ℕ) < t then (blk D m (x i)).card else D.card + 1

lemma lex_lt {n : ℕ} (u v : Fin n → ℕ) (i : Fin n) (h1 : ∀ j : Fin n, j < i → u j = v j)
    (h2 : u i < v i) : toLex u < toLex v := ⟨i, h1, h2⟩

lemma blk_card_le {y : A × Finset B} : (blk D m y).card ≤ D.card := card_le_card (filter_subset _ _)

theorem aug_main {H : BipartiteHypergraph A B} {r : ℕ} (hr : 2 ≤ r)
    (hedge : ∀ e ∈ H.edges, e.2.card + 1 ≤ r)
    (hτ : ∀ S : Finset A, TauGreaterThan (H.link S) ((2 * (r : ℤ) - 3) * ((S.card : ℤ) - 1)))
    (ha0 : a0 ∉ D) :
    ∀ (p : Lex (Fin (D.card + 1) → ℕ)) (m : A → Finset B) (x : ℕ → A × Finset B) (t : ℕ),
      Valid H.edges D a0 m x t → toLex (pot D m x t) = p →
        ∃ m' : A → Finset B, MatchOn H.edges (insert a0 D) m' := by
  intro p
  induction p using WellFoundedLT.induction with
  | ind p IH =>
  intro m x t V hp
  subst hp
  by_cases hlast : ∃ k, t = k + 1 ∧ blk D m (x k) = ∅
  · obtain ⟨k, rfl, hk⟩ := hlast
    have hdisjD : ∀ a ∈ D, Disjoint (m a) (x k).2 := by
      intro a ha
      by_contra hc
      have : a ∈ blk D m (x k) := mem_blk.2 ⟨ha, hc⟩
      rw [hk] at this
      exact notMem_empty a this
    rcases V.x_root k (Nat.lt_succ_self k) with hroot | ⟨j, hjk, hj⟩
    · refine ⟨Function.update m a0 (x k).2, ?_, ?_⟩
      · intro a ha
        rcases mem_insert.1 ha with rfl | ha
        · rw [Function.update_self]
          have : (a, (x k).2) = x k := by rw [← hroot]
          rw [this]; exact V.x_mem k (Nat.lt_succ_self k)
        · have hne : a ≠ a0 := fun h => ha0 (h ▸ ha)
          rw [Function.update_of_ne hne]; exact V.m_mem a ha
      · intro a ha a' ha' hne
        rcases mem_insert.1 ha with rfl | ha
        · rcases mem_insert.1 ha' with rfl | ha'
          · exact absurd rfl hne
          · have hne' : a' ≠ a := fun h => ha0 (h ▸ ha')
            rw [Function.update_self, Function.update_of_ne hne']
            exact (hdisjD a' ha').symm
        · have hne1 : a ≠ a0 := fun h => ha0 (h ▸ ha)
          have haD : a ∈ D := ha
          rcases mem_insert.1 ha' with h' | ha'D
          · rw [h', Function.update_self, Function.update_of_ne hne1]
            exact hdisjD a haD
          · have hne2 : a' ≠ a0 := fun h => ha0 (h ▸ ha'D)
            rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
            exact V.m_disj a haD a' ha'D hne
    · obtain ⟨V', hbu⟩ := swap_valid V hdisjD hjk hj
      have hjD : j < D.card + 1 := by have := V.t_le; omega
      refine IH _ ?_ _ x (j + 1) V' rfl
      apply lex_lt _ _ ⟨j, hjD⟩
      · intro i hi
        have hi' : (i : ℕ) < j := hi
        simp only [pot, show (i : ℕ) < j + 1 by omega, show (i : ℕ) < k + 1 by omega, if_true]
        rw [hbu i (by omega)]
        apply congrArg
        apply erase_eq_of_notMem
        intro h
        exact disjoint_left.1 (blk_disj V hi' (by omega)) h hj
      · simp only [pot, show j < j + 1 by omega, show j < k + 1 by omega, if_true]
        rw [hbu j hjk, card_erase_of_mem hj]
        have := card_pos.2 ⟨_, hj⟩
        omega
  · push Not at hlast
    have hall : ∀ i < t, (blk D m (x i)).Nonempty := by
      intro i hi
      by_cases h : i + 1 < t
      · exact V.x_ne i h
      · exact hlast i (by omega)
    obtain ⟨e, he, hroot, hW⟩ := exists_ext hr hedge hτ ha0 V hall
    have htD : t ≤ D.card := (card_BA V hall).trans (card_le_card BA_sub)
    have V' := ext_valid V he hroot hW hall htD
    refine IH _ ?_ _ _ _ V' rfl
    apply lex_lt _ _ ⟨t, by omega⟩
    · intro i hi
      have hi' : (i : ℕ) < t := hi
      simp only [pot, show (i : ℕ) < t + 1 by omega, hi', if_true, extx_lt e hi']
    · simp only [pot, show t < t + 1 by omega, lt_irrefl, if_true, if_false, extx_self]
      have := blk_card_le (D := D) (m := m) (y := e)
      omega

theorem matchOn_all {H : BipartiteHypergraph A B} {r : ℕ} (hr : 2 ≤ r)
    (hedge : ∀ e ∈ H.edges, e.2.card + 1 ≤ r)
    (hτ : ∀ S : Finset A, TauGreaterThan (H.link S) ((2 * (r : ℤ) - 3) * ((S.card : ℤ) - 1)))
    (D : Finset A) : ∃ m : A → Finset B, MatchOn H.edges D m := by
  induction D using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, fun a ha => absurd ha (notMem_empty a),
      fun a ha => absurd ha (notMem_empty a)⟩
  | insert a0 D ha0 ih =>
    obtain ⟨m, hm1, hm2⟩ := ih
    have V : Valid H.edges D a0 m (fun _ => (a0, ∅)) 0 :=
      { m_mem := hm1, m_disj := hm2, t_le := Nat.zero_le _,
        x_mem := fun i hi => absurd hi (Nat.not_lt_zero _),
        x_disj := fun _ i _ hi => absurd hi (Nat.not_lt_zero _),
        x_blk := fun _ i _ hi => absurd hi (Nat.not_lt_zero _),
        x_root := fun i hi => absurd hi (Nat.not_lt_zero _),
        x_ne := fun i hi => absurd hi (Nat.not_lt_zero _) }
    exact aug_main hr hedge hτ ha0 _ m _ 0 V rfl

theorem r_ge_two {H : BipartiteHypergraph A B} {r : ℕ}
    (hτ : ∀ S : Finset A, TauGreaterThan (H.link S) ((2 * (r : ℤ) - 3) * ((S.card : ℤ) - 1))) :
    2 ≤ r := by
  by_contra hr
  push Not at hr
  have h := hτ ∅ ∅ (by simp; omega)
  apply h
  intro f hf
  unfold BipartiteHypergraph.link at hf
  simp at hf

end MHx_HX

theorem solution {A B : Type*} [Fintype A] [Fintype B] (H : BipartiteHypergraph A B) (r : ℕ)
    (hedge : ∀ e ∈ H.edges, e.2.card + 1 ≤ r)
    (hτ : ∀ S : Finset A, TauGreaterThan (H.link S) ((2 * (r : ℤ) - 3) * ((S.card : ℤ) - 1))) :
    H.HasSaturatingMatching := by
  obtain ⟨m, hm1, hm2⟩ := MHx_HX.matchOn_all (MHx_HX.r_ge_two hτ) hedge hτ Finset.univ
  exact ⟨m, fun a => hm1 a (Finset.mem_univ a),
    fun a a' hne => hm2 a (Finset.mem_univ a) a' (Finset.mem_univ a') hne⟩
