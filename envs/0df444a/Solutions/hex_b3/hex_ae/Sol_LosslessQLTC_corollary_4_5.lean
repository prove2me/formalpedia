-- Prove2me | solution 1 for LosslessQLTC.corollary_4_5
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:54:49.796512+00:00
-- url     : https://prove2.me/submissions/97f34975-87ab-479f-bd84-2a126ae4bbbe

import Mathlib
import Definitions.hex_6d.hex_24.Def_LosslessQLTC_Heavy

open LosslessQLTC

namespace L4

variable {k r : ℕ} (X : SquareComplex k) (f : Level X r → ZMod 2) (γ : ℕ → ℝ)

lemma up_card {x y : X.Vtx} (h : X.up x y) : (X.type y).card = (X.type x).card + 1 := by
  obtain ⟨i, hi, he⟩ := X.up_type h
  rw [he, Finset.card_insert_of_notMem hi]

lemma mem_Ch {u v : X.Vtx} : u ∈ Ch X f γ v ↔ u ∈ heavy X f γ ∧ X.up u v := by
  unfold Ch; simp

lemma terOf_terminal {v : X.Vtx} (h : v ∈ terminals X f γ) : terOf X f γ v = {v} := by
  unfold terOf
  cases (X.type v).card <;> simp [terAux, h]

lemma not_terminal_of_Ch {c u : X.Vtx} (h : c ∈ Ch X f γ u) : u ∉ terminals X f γ := by
  intro ht
  unfold terminals at ht
  rw [Finset.mem_filter] at ht
  rw [ht.2] at h
  simp at h

lemma terOf_nonterminal {v : X.Vtx} (h : v ∉ terminals X f γ) (hne : (Ch X f γ v).Nonempty) :
    terOf X f γ v = (Ch X f γ v).biUnion (terOf X f γ) := by
  obtain ⟨c, hc⟩ := hne
  have hl := up_card X ((mem_Ch X f γ).1 hc).2
  have h1 : terOf X f γ v = terAux X f γ ((X.type c).card + 1) v := by
    unfold terOf; rw [hl]
  rw [h1]
  simp only [terAux, if_neg h]
  refine Finset.biUnion_congr rfl fun u hu => ?_
  have hl' := up_card X ((mem_Ch X f γ).1 hu).2
  unfold terOf
  have : (X.type u).card = (X.type c).card := by omega
  rw [this]

lemma terOf_subset {c u : X.Vtx} (hc : c ∈ Ch X f γ u) : terOf X f γ c ⊆ terOf X f γ u := by
  rw [terOf_nonterminal X f γ (not_terminal_of_Ch X f γ hc) ⟨c, hc⟩]
  exact Finset.subset_biUnion_of_mem _ hc

lemma Ch_nonempty_of {u : X.Vtx} (hu : u ∈ heavy X f γ) (ht : u ∉ terminals X f γ) :
    (Ch X f γ u).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro he
  exact ht (by unfold terminals; rw [Finset.mem_filter]; exact ⟨hu, he⟩)

lemma terOf_nonempty : ∀ n : ℕ, ∀ u : X.Vtx, (X.type u).card = n → u ∈ heavy X f γ →
    (terOf X f γ u).Nonempty := by
  intro n
  induction n with
  | zero =>
    intro u hn hu
    by_cases ht : u ∈ terminals X f γ
    · rw [terOf_terminal X f γ ht]; exact Finset.singleton_nonempty u
    · obtain ⟨c, hc⟩ := Ch_nonempty_of X f γ hu ht
      have := up_card X ((mem_Ch X f γ).1 hc).2
      omega
  | succ n ih =>
    intro u hn hu
    by_cases ht : u ∈ terminals X f γ
    · rw [terOf_terminal X f γ ht]; exact Finset.singleton_nonempty u
    · obtain ⟨c, hc⟩ := Ch_nonempty_of X f γ hu ht
      have := up_card X ((mem_Ch X f γ).1 hc).2
      obtain ⟨t, ht'⟩ := ih c (by omega) ((mem_Ch X f γ).1 hc).1
      exact ⟨t, terOf_subset X f γ hc ht'⟩

noncomputable def SameS (a : X.Vtx) (S : Finset X.Vtx) : ℝ :=
  ∑ J ∈ Finset.powersetCard ((X.type a).card - 1) Finset.univ,
    max ((((S.filter fun u => X.type u = J).card : ℝ)) - 1) 0

open scoped Classical in
noncomputable def LightSet (a : X.Vtx) (S : Finset X.Vtx) : Finset (Finset X.Vtx) :=
  (Finset.univ : Finset (Finset X.Vtx)).filter fun Q =>
    ∃ b b' c, Q = {a, b, b', c} ∧ X.Square a b b' c ∧ b ∈ S ∧ b' ∈ S ∧
      c ∉ heavy X f γ

lemma SameS_nonneg (a : X.Vtx) (S : Finset X.Vtx) : 0 ≤ SameS X a S :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

lemma SameS_mono (a : X.Vtx) {S T : Finset X.Vtx} (h : S ⊆ T) : SameS X a S ≤ SameS X a T := by
  unfold SameS
  refine Finset.sum_le_sum fun J _ => ?_
  exact max_le_max (sub_le_sub_right
    (Nat.cast_le.2 (Finset.card_le_card (Finset.filter_subset_filter _ h))) 1) le_rfl

lemma LightSet_mono (a : X.Vtx) {S T : Finset X.Vtx} (h : S ⊆ T) :
    LightSet X f γ a S ⊆ LightSet X f γ a T := by
  intro Q hQ
  unfold LightSet at hQ ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢
  obtain ⟨b1, b2, c, h1, h2, h3, h4, h5⟩ := hQ
  exact ⟨b1, b2, c, h1, h2, h h3, h h4, h5⟩

lemma key (a : X.Vtx) : ∀ S : Finset X.Vtx, S ⊆ Ch X f γ a → S.Nonempty →
    ((S.biUnion (terOf X f γ)).card : ℝ) + S.card ≤
      1 + SameS X a S + ((LightSet X f γ a S).card : ℝ) +
        ∑ u ∈ S, ((terOf X f γ u).card : ℝ) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _ h; exact absurd h (by simp)
  | insert b S hb ih =>
    intro hsub hne
    have hbCh : b ∈ Ch X f γ a := hsub (Finset.mem_insert_self b S)
    have hSsub : S ⊆ Ch X f γ a := fun x hx => hsub (Finset.mem_insert_of_mem hx)
    have hba : X.up b a := ((mem_Ch X f γ).1 hbCh).2
    have hsn := SameS_nonneg X a (insert b S)
    have hln : (0 : ℝ) ≤ ((LightSet X f γ a (insert b S)).card : ℝ) := Nat.cast_nonneg _
    rw [Finset.biUnion_insert, Finset.sum_insert hb, Finset.card_insert_of_notMem hb]
    push_cast
    by_cases hS : S.Nonempty
    · have ih' := ih hSsub hS
      have hU : (((terOf X f γ b ∪ S.biUnion (terOf X f γ)).card : ℕ) : ℝ) ≤
          ((terOf X f γ b).card : ℝ) + ((S.biUnion (terOf X f γ)).card : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
      have hm1 := SameS_mono X a (Finset.subset_insert b S)
      have hm2 : ((LightSet X f γ a S).card : ℝ) ≤ ((LightSet X f γ a (insert b S)).card : ℝ) :=
        Nat.cast_le.2 (Finset.card_le_card (LightSet_mono X f γ a (Finset.subset_insert b S)))
      by_cases h0 : ∃ b' ∈ S, X.type b' = X.type b
      · -- same type: Same increases
        obtain ⟨b', hb', hty⟩ := h0
        have hJ : X.type b ∈ Finset.powersetCard ((X.type a).card - 1)
            (Finset.univ : Finset (Fin k)) := by
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          have := up_card X hba; omega
        have hinc : SameS X a S + 1 ≤ SameS X a (insert b S) := by
          unfold SameS
          rw [← Finset.add_sum_erase _ _ hJ, ← Finset.add_sum_erase _ _ hJ]
          have h1 : ∑ J ∈ (Finset.powersetCard ((X.type a).card - 1)
                (Finset.univ : Finset (Fin k))).erase (X.type b),
              max ((((S.filter fun u => X.type u = J).card : ℝ)) - 1) 0 ≤
              ∑ J ∈ (Finset.powersetCard ((X.type a).card - 1)
                (Finset.univ : Finset (Fin k))).erase (X.type b),
              max (((((insert b S).filter fun u => X.type u = J).card : ℝ)) - 1) 0 :=
            Finset.sum_le_sum fun J _ => max_le_max (sub_le_sub_right
              (Nat.cast_le.2 (Finset.card_le_card
                (Finset.filter_subset_filter _ (Finset.subset_insert b S)))) 1) le_rfl
          have hc : ((insert b S).filter fun u => X.type u = X.type b).card =
              (S.filter fun u => X.type u = X.type b).card + 1 := by
            rw [Finset.filter_insert, if_pos rfl, Finset.card_insert_of_notMem]
            intro hmem; exact hb (Finset.mem_filter.1 hmem).1
          have hpos : 1 ≤ (S.filter fun u => X.type u = X.type b).card :=
            Finset.card_pos.2 ⟨b', Finset.mem_filter.2 ⟨hb', hty⟩⟩
          have hpos' : (1 : ℝ) ≤ ((S.filter fun u => X.type u = X.type b).card : ℝ) := by
            exact_mod_cast hpos
          rw [hc]
          push_cast
          rw [max_eq_left (by linarith), max_eq_left (by linarith)]
          linarith
        linarith
      · push_neg at h0
        by_cases h1 : ∃ b' ∈ S, ∃ c, X.Square a b b' c ∧ c ∈ heavy X f γ
        · obtain ⟨b', hb', c, hsq, hc⟩ := h1
          obtain ⟨hcb, hcb', _, _⟩ := X.square_up hsq
          have hc1 : c ∈ Ch X f γ b := (mem_Ch X f γ).2 ⟨hc, hcb⟩
          have hc2 : c ∈ Ch X f γ b' := (mem_Ch X f γ).2 ⟨hc, hcb'⟩
          obtain ⟨t, ht⟩ := terOf_nonempty X f γ _ c rfl hc
          have ht1 : t ∈ terOf X f γ b := terOf_subset X f γ hc1 ht
          have ht2 : t ∈ S.biUnion (terOf X f γ) :=
            Finset.mem_biUnion.2 ⟨b', hb', terOf_subset X f γ hc2 ht⟩
          have hi : 1 ≤ (terOf X f γ b ∩ S.biUnion (terOf X f γ)).card :=
            Finset.card_pos.2 ⟨t, Finset.mem_inter.2 ⟨ht1, ht2⟩⟩
          have hui := Finset.card_union_add_card_inter (terOf X f γ b) (S.biUnion (terOf X f γ))
          have hU' : (((terOf X f γ b ∪ S.biUnion (terOf X f γ)).card : ℕ) : ℝ) + 1 ≤
              ((terOf X f γ b).card : ℝ) + ((S.biUnion (terOf X f γ)).card : ℝ) := by
            exact_mod_cast (by omega : (terOf X f γ b ∪ S.biUnion (terOf X f γ)).card + 1 ≤
              (terOf X f γ b).card + (S.biUnion (terOf X f γ)).card)
          linarith
        · push_neg at h1
          obtain ⟨b', hb'⟩ := hS
          have hb'a : X.up b' a := ((mem_Ch X f γ).1 (hSsub hb')).2
          have hne' : X.type b ≠ X.type b' := fun h => h0 b' hb' h.symm
          obtain ⟨c, hsq, _⟩ := X.complete_top hba hb'a hne'
          have hcl : c ∉ heavy X f γ := h1 b' hb' c hsq
          have hin : ({a, b, b', c} : Finset X.Vtx) ∈ LightSet X f γ a (insert b S) := by
            unfold LightSet
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨b, b', c, rfl, hsq, Finset.mem_insert_self b S,
              Finset.mem_insert_of_mem hb', hcl⟩
          have hnotin : ({a, b, b', c} : Finset X.Vtx) ∉ LightSet X f γ a S := by
            intro hQ
            unfold LightSet at hQ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ
            obtain ⟨b1, b2, c1, hQe, hsq1, hb1, hb2, _⟩ := hQ
            have hbm : b ∈ ({a, b1, b2, c1} : Finset X.Vtx) := by
              rw [← hQe]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hbm
            obtain ⟨hc1b1, _, hb1a, _⟩ := X.square_up hsq1
            have e1 := up_card X hba
            have e2 := up_card X hc1b1
            have e3 := up_card X hb1a
            rcases hbm with h | h | h | h
            · rw [h] at e1; omega
            · exact hb (h ▸ hb1)
            · exact hb (h ▸ hb2)
            · rw [h] at e1; omega
          have hlt : (LightSet X f γ a S).card < (LightSet X f γ a (insert b S)).card :=
            Finset.card_lt_card ((Finset.ssubset_iff_of_subset
              (LightSet_mono X f γ a (Finset.subset_insert b S))).2 ⟨_, hin, hnotin⟩)
          have hlt' : ((LightSet X f γ a S).card : ℝ) + 1 ≤
              ((LightSet X f γ a (insert b S)).card : ℝ) := by exact_mod_cast hlt
          linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      simp only [Finset.biUnion_empty, Finset.union_empty, Finset.sum_empty, Finset.card_empty]
      push_cast
      linarith

lemma same_nonneg (a : X.Vtx) : 0 ≤ same X f γ a := by
  unfold same
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun _ _ => le_max_right _ _

lemma light_nonneg (a : X.Vtx) : 0 ≤ light X f γ a := by
  unfold light; exact Nat.cast_nonneg _

lemma lemma43 (a : X.Vtx) (ha : a ∈ heavy X f γ) :
    excess X f γ a ≤ same X f γ a + light X f γ a + ∑ x ∈ Ch X f γ a, excess X f γ x := by
  by_cases ht : a ∈ terminals X f γ
  · have hCh : Ch X f γ a = ∅ := by
      unfold terminals at ht; exact (Finset.mem_filter.1 ht).2
    have h1 := same_nonneg X f γ a
    have h2 := light_nonneg X f γ a
    unfold excess
    rw [terOf_terminal X f γ ht, hCh]
    simp
    linarith
  · have hne := Ch_nonempty_of X f γ ha ht
    have hk := key X f γ a (Ch X f γ a) (Finset.Subset.refl _) hne
    obtain ⟨c, hc⟩ := hne
    have hl := up_card X ((mem_Ch X f γ).1 hc).2
    have hs : same X f γ a = SameS X a (Ch X f γ a) := by
      unfold same SameS
      rw [if_neg (by omega)]
    have hli : light X f γ a = ((LightSet X f γ a (Ch X f γ a)).card : ℝ) := rfl
    have hsum : ∑ x ∈ Ch X f γ a, excess X f γ x =
        ∑ x ∈ Ch X f γ a, ((terOf X f γ x).card : ℝ) - ((Ch X f γ a).card : ℝ) := by
      unfold excess
      rw [Finset.sum_sub_distrib]
      simp
    have he : excess X f γ a = (((Ch X f γ a).biUnion (terOf X f γ)).card : ℝ) - 1 := by
      unfold excess
      rw [terOf_nonterminal X f γ ht ⟨c, hc⟩]
    rw [he, hs, hli, hsum]
    linarith


lemma supp_level {a : X.Vtx} (h : a ∈ supportSet X f) : (X.type a).card = r := by
  unfold supportSet at h
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.1 h
  exact x.2

lemma heavyBelow_level : ∀ n : ℕ, n ≤ r → ∀ v : X.Vtx, v ∈ heavyBelow X f γ n →
    (X.type v).card = r - n := by
  intro n hn v h
  cases n with
  | zero => simpa [heavyBelow] using supp_level X f (by simpa [heavyBelow] using h)
  | succ n =>
    simp only [heavyBelow, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h.2.1

lemma level_heavyLevel {l : ℕ} {v : X.Vtx} (h : v ∈ heavyLevel X f γ l) :
    (X.type v).card = l := by
  unfold heavyLevel at h
  split_ifs at h with h1 h2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    obtain ⟨a, ha, hup⟩ := h
    have e1 := supp_level X f ha
    have e2 := up_card X hup
    omega
  · have := heavyBelow_level X f γ (r - l) (by omega) v h
    omega
  · simp at h

lemma heavyLevel_sub {l : ℕ} (hl : l ≤ r + 1) {v : X.Vtx} (h : v ∈ heavyLevel X f γ l) :
    v ∈ heavy X f γ := by
  unfold heavy
  exact Finset.mem_biUnion.2 ⟨l, Finset.mem_range.2 (by omega), h⟩

lemma Ch_eq {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ r + 1) {a : X.Vtx}
    (ha : a ∈ heavyLevel X f γ i) :
    Ch X f γ a = (heavyLevel X f γ (i - 1)).filter fun u => X.up u a := by
  ext u
  rw [mem_Ch, Finset.mem_filter]
  constructor
  · rintro ⟨hu, hup⟩
    refine ⟨?_, hup⟩
    unfold heavy at hu
    obtain ⟨l, _, hul⟩ := Finset.mem_biUnion.1 hu
    have e1 := level_heavyLevel X f γ hul
    have e2 := level_heavyLevel X f γ ha
    have e3 := up_card X hup
    have : l = i - 1 := by omega
    rw [← this]; exact hul
  · rintro ⟨hu, hup⟩
    exact ⟨heavyLevel_sub X f γ (by omega) hu, hup⟩

lemma weight_nonneg (v : X.Vtx) : 0 ≤ weight X v := by
  unfold weight; positivity

lemma excess_nonneg {u : X.Vtx} (hu : u ∈ heavy X f γ) : 0 ≤ excess X f γ u := by
  unfold excess
  have h := Finset.card_pos.2 (terOf_nonempty X f γ _ u rfl hu)
  have : (1 : ℝ) ≤ ((terOf X f γ u).card : ℝ) := by exact_mod_cast h
  linarith

lemma parent_sum (x : X.Vtx) :
    ∑ a ∈ Finset.univ.filter (fun a => X.up x a), weight X a ≤
      ((k : ℝ) - (X.type x).card) * weight X x := by
  have h1 : ∑ a ∈ Finset.univ.filter (fun a => X.up x a), weight X a ≤
      ∑ a : X.Vtx, ∑ j ∈ Finset.univ \ X.type x,
        (if X.up x a ∧ X.type a = insert j (X.type x) then weight X a else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun a _ => ?_
    have hnn : ∀ j ∈ Finset.univ \ X.type x,
        (0 : ℝ) ≤ (if X.up x a ∧ X.type a = insert j (X.type x) then weight X a else 0) := by
      intro j _; split_ifs
      · exact weight_nonneg X a
      · exact le_rfl
    split_ifs with hup
    · obtain ⟨j, hj, he⟩ := X.up_type hup
      have hjm : j ∈ Finset.univ \ X.type x := by simp [hj]
      have := Finset.single_le_sum hnn hjm
      rw [if_pos ⟨hup, he⟩] at this
      exact this
    · exact Finset.sum_nonneg hnn
  rw [Finset.sum_comm] at h1
  have h2 : ∀ j ∈ Finset.univ \ X.type x,
      ∑ a : X.Vtx, (if X.up x a ∧ X.type a = insert j (X.type x) then weight X a else 0)
        = weight X x := by
    intro j hj
    have hj' : j ∉ X.type x := by simpa using hj
    rw [← Finset.sum_filter]
    have hw : ∀ a ∈ Finset.univ.filter (fun a => X.up x a ∧ X.type a = insert j (X.type x)),
        weight X a = weight X x / (X.D j : ℝ) := by
      intro a ha
      have he := (Finset.mem_filter.1 ha).2.2
      unfold weight prodD
      rw [he, Finset.prod_insert hj']
      push_cast
      rw [div_div, mul_comm]
    rw [Finset.sum_congr rfl hw, Finset.sum_const, X.deg_up x j hj', nsmul_eq_mul]
    have : (0 : ℝ) < (X.D j : ℝ) := by exact_mod_cast X.D_pos j
    field_simp
  rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul] at h1
  have hc : ((Finset.univ \ X.type x).card : ℝ) = (k : ℝ) - (X.type x).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub]
    simpa using Finset.card_le_univ (X.type x)
  rw [hc] at h1
  exact h1

lemma thm44 (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ r + 1) :
    excessNorm X f γ i ≤
      ((k : ℝ) - i + 1) * excessNorm X f γ (i - 1) + sameNorm X f γ i + lightNorm X f γ i := by
  have hA : excessNorm X f γ i ≤ sameNorm X f γ i + lightNorm X f γ i +
      ∑ a ∈ heavyLevel X f γ i, ∑ x ∈ heavyLevel X f γ (i - 1),
        (if X.up x a then excess X f γ x * weight X a else 0) := by
    unfold excessNorm sameNorm lightNorm
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a ha => ?_
    have h43 := lemma43 X f γ a (heavyLevel_sub X f γ hi2 ha)
    have hw := weight_nonneg X a
    rw [Ch_eq X f γ hi1 hi2 ha] at h43
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    nlinarith [mul_le_mul_of_nonneg_right h43 hw]
  have hB : ∑ a ∈ heavyLevel X f γ i, ∑ x ∈ heavyLevel X f γ (i - 1),
        (if X.up x a then excess X f γ x * weight X a else 0) ≤
      ((k : ℝ) - i + 1) * excessNorm X f γ (i - 1) := by
    rw [Finset.sum_comm]
    unfold excessNorm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have hE := excess_nonneg X f γ (heavyLevel_sub X f γ (by omega : i - 1 ≤ r + 1) hx)
    have hlev := level_heavyLevel X f γ hx
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    have hsub : ∑ a ∈ (heavyLevel X f γ i).filter (fun a => X.up x a), weight X a ≤
        ∑ a ∈ Finset.univ.filter (fun a => X.up x a), weight X a :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ (Finset.subset_univ _))
        (fun a _ _ => weight_nonneg X a)
    have hp := parent_sum X x
    rw [hlev] at hp
    have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
      rw [Nat.cast_sub hi1]; simp
    rw [hcast] at hp
    have : ∑ a ∈ (heavyLevel X f γ i).filter (fun a => X.up x a), weight X a ≤
        ((k : ℝ) - i + 1) * weight X x := by linarith
    calc excess X f γ x * ∑ a ∈ (heavyLevel X f γ i).filter (fun a => X.up x a), weight X a
        ≤ excess X f γ x * (((k : ℝ) - i + 1) * weight X x) :=
          mul_le_mul_of_nonneg_left this hE
      _ = ((k : ℝ) - i + 1) * (excess X f γ x * weight X x) := by ring
  linarith


lemma excessNorm_zero : excessNorm X f γ 0 = 0 := by
  unfold excessNorm
  refine Finset.sum_eq_zero fun a ha => ?_
  have hlev := level_heavyLevel X f γ ha
  have hh := heavyLevel_sub X f γ (Nat.zero_le _) ha
  have ht : a ∈ terminals X f γ := by
    by_contra ht
    obtain ⟨c, hc⟩ := Ch_nonempty_of X f γ hh ht
    have := up_card X ((mem_Ch X f γ).1 hc).2
    omega
  unfold excess
  rw [terOf_terminal X f γ ht]
  simp

lemma cor45 (hr : r < k) : ∀ i : ℕ, i ≤ r + 1 →
    excessNorm X f γ i ≤
      ∑ j ∈ Finset.Icc 1 i, (((k - j).factorial : ℝ) / ((k - i).factorial : ℝ)) *
        (sameNorm X f γ j + lightNorm X f γ j) := by
  intro i
  induction i with
  | zero => intro _; rw [excessNorm_zero]; simp
  | succ i ih =>
    intro hi
    have h44 := thm44 X f γ (i + 1) (by omega) hi
    have ih' := ih (by omega)
    simp only [Nat.add_sub_cancel] at h44
    have hki : ((k : ℝ) - ((i + 1 : ℕ) : ℝ) + 1) = ((k - i : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hki] at h44
    have hfac : (k - i).factorial = (k - i) * (k - (i + 1)).factorial := by
      have : k - i = (k - (i + 1)) + 1 := by omega
      rw [this, Nat.factorial_succ]
    have hpos : (0 : ℝ) < ((k - (i + 1)).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos _
    have hpos2 : (0 : ℝ) < ((k - i : ℕ) : ℝ) := by
      have : 0 < k - i := by omega
      exact_mod_cast this
    have hnn : (0 : ℝ) ≤ ((k - i : ℕ) : ℝ) := hpos2.le
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hstep : ((k - i : ℕ) : ℝ) * ∑ j ∈ Finset.Icc 1 i,
          (((k - j).factorial : ℝ) / ((k - i).factorial : ℝ)) *
            (sameNorm X f γ j + lightNorm X f γ j) =
        ∑ j ∈ Finset.Icc 1 i, (((k - j).factorial : ℝ) / ((k - (i + 1)).factorial : ℝ)) *
            (sameNorm X f γ j + lightNorm X f γ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hfac]
      push_cast
      field_simp
    have hlast : (((k - (i + 1)).factorial : ℝ) / ((k - (i + 1)).factorial : ℝ)) = 1 :=
      div_self hpos.ne'
    rw [hlast, one_mul, ← hstep]
    have := mul_le_mul_of_nonneg_left ih' hnn
    linarith

end L4

theorem solution {k r : ℕ} (X : SquareComplex k) (hr : r < k) (f : Level X r → ZMod 2)
    (γ : ℕ → ℝ) (hγ : IsThresholds k r γ) (i : ℕ) (hi : i ≤ r + 1) :
    excessNorm X f γ i ≤
      ∑ j ∈ Finset.Icc 1 i, (((k - j).factorial : ℝ) / ((k - i).factorial : ℝ)) *
        (sameNorm X f γ j + lightNorm X f γ j) :=
  L4.cor45 X f γ hr i hi
