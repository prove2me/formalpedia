-- Prove2me | solution 1 for PowerOfDUniversality.Diffusion.proposition_3_5_rule_general
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:58:44.424164+00:00
-- url     : https://prove2.me/submissions/7e642202-4c59-454b-a6f8-f9605f15bbd1

import Mathlib
import Definitions.hex_3d.hex_50.Def_PowerOfDUniversality_Diffusion_Schemes

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion.Prop35G

open PowerOfDUniversality.Diffusion

lemma le_orderedLen_iff (N : ℕ) (b : ℕ∞) (Q : ℕ → ℕ) (hQ : IsOccupancy N b Q)
    (c : ℕ) (hc1 : 1 ≤ c) (hcN : c ≤ N) (i : ℕ) :
    i ≤ orderedLen N Q c ↔ N + 1 ≤ Q i + c := by
  obtain ⟨h0, hanti, _, M, hM⟩ := hQ
  have hbdd : BddAbove {i : ℕ | N + 1 ≤ Q i + c} := by
    refine ⟨M, fun j hj => ?_⟩
    by_contra h
    push Not at h
    have := hM j h.le
    simp only [Set.mem_ofPred_eq] at hj
    omega
  have hne : ({i : ℕ | N + 1 ≤ Q i + c}).Nonempty := ⟨0, by simp [h0]; omega⟩
  constructor
  · intro hi
    have hmem := Nat.sSup_mem hne hbdd
    have := hanti hi
    simp only [Set.mem_ofPred_eq] at hmem
    unfold orderedLen at this
    omega
  · intro hi
    exact le_csSup hbdd hi

lemma orderedLen_le_b (N : ℕ) (b : ℕ∞) (Q : ℕ → ℕ) (hQ : IsOccupancy N b Q)
    (c : ℕ) (hc1 : 1 ≤ c) (hcN : c ≤ N) : ((orderedLen N Q c : ℕ) : ℕ∞) ≤ b := by
  by_contra h
  push Not at h
  have h1 := (le_orderedLen_iff N b Q hQ c hc1 hcN (orderedLen N Q c)).mp le_rfl
  have h2 := hQ.2.2.1 _ h
  omega

lemma arrive_apply (b : ℕ∞) (N : ℕ) (Q : ℕ → ℕ) (c : ℕ) (i : ℕ) :
    arrive b N Q c i = Q i +
      (if ((orderedLen N Q c : ℕ) : ℕ∞) < b ∧ i = orderedLen N Q c + 1 then 1 else 0) := by
  unfold arrive
  by_cases h : ((orderedLen N Q c : ℕ) : ℕ∞) < b
  · rw [if_pos h]
    by_cases hi : i = orderedLen N Q c + 1
    · subst hi; simp [h]
    · rw [Function.update_of_ne hi, if_neg (fun e => hi e.2)]; simp
  · rw [if_neg h, if_neg (fun e => h e.1)]; simp

lemma depart_apply (N : ℕ) (Q : ℕ → ℕ) (k : ℕ) (i : ℕ) :
    depart N Q k i = Q i -
      (if 1 ≤ orderedLen N Q k ∧ i = orderedLen N Q k then 1 else 0) := by
  unfold depart
  by_cases h : 1 ≤ orderedLen N Q k
  · rw [if_pos h]
    by_cases hi : i = orderedLen N Q k
    · subst hi; simp [h]
    · rw [Function.update_of_ne hi, if_neg (fun e => hi e.2)]; simp
  · rw [if_neg h, if_neg (fun e => h e.1)]; simp

lemma occ_arrive (N : ℕ) (b : ℕ∞) (Q : ℕ → ℕ) (hQ : IsOccupancy N b Q)
    (c : ℕ) (hc1 : 1 ≤ c) (hcN : c ≤ N) : IsOccupancy N b (arrive b N Q c) := by
  obtain ⟨I, hI⟩ : ∃ I, orderedLen N Q c = I := ⟨_, rfl⟩
  have hl := le_orderedLen_iff N b Q hQ c hc1 hcN
  have f1 := (hl I).mp (le_of_eq hI.symm)
  have f2 : ¬ N + 1 ≤ Q (I + 1) + c := fun h => by have := (hl (I + 1)).mpr h; omega
  obtain ⟨h0, hanti, hzero, M, hM⟩ := hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [arrive_apply, hI, h0]; simp
  · intro i j hij
    show arrive b N Q c j ≤ arrive b N Q c i
    rw [arrive_apply, arrive_apply, hI]
    have := hanti hij
    by_cases hj : j = I + 1
    · subst hj
      by_cases hi : i = I + 1
      · subst hi; exact le_rfl
      · have : Q I ≤ Q i := hanti (by omega)
        split_ifs <;> omega
    · split_ifs <;> omega
  · intro i hi
    rw [arrive_apply, hI, hzero i hi]
    rw [if_neg]
    rintro ⟨h1, rfl⟩
    have : ((I : ℕ∞) + 1) ≤ b := Order.add_one_le_of_lt h1
    push_cast at hi
    exact absurd (lt_of_le_of_lt this hi) (lt_irrefl _)
  · refine ⟨M + I + 2, fun i hi => ?_⟩
    rw [arrive_apply, hI, hM i (by omega)]
    rw [if_neg (fun e => by omega)]

lemma occ_depart (N : ℕ) (b : ℕ∞) (Q : ℕ → ℕ) (hQ : IsOccupancy N b Q)
    (k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) : IsOccupancy N b (depart N Q k) := by
  obtain ⟨I, hI⟩ : ∃ I, orderedLen N Q k = I := ⟨_, rfl⟩
  have hl := le_orderedLen_iff N b Q hQ k hk1 hkN
  have f1 := (hl I).mp (le_of_eq hI.symm)
  have f2 : ¬ N + 1 ≤ Q (I + 1) + k := fun h => by have := (hl (I + 1)).mpr h; omega
  obtain ⟨h0, hanti, hzero, M, hM⟩ := hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [depart_apply, hI, h0]; split_ifs <;> omega
  · intro i j hij
    show depart N Q k j ≤ depart N Q k i
    rw [depart_apply, depart_apply, hI]
    have := hanti hij
    by_cases hi : i = I
    · subst hi
      by_cases hj : j = i
      · subst hj; exact le_rfl
      · have : Q j ≤ Q (i + 1) := hanti (by omega)
        split_ifs <;> omega
    · split_ifs <;> omega
  · intro i hi
    rw [depart_apply, hzero i hi]
    simp
  · exact ⟨M, fun i hi => by rw [depart_apply, hM i hi]; simp⟩

/-- `|Q_i − Q'_i|` in `ℕ`. -/
def g (Q Q' : ℕ → ℕ) (i : ℕ) : ℕ := Q i - Q' i + (Q' i - Q i)

/-- The partial-sum bound `∑_{i<K} |Q_i − Q'_i| ≤ D` for every `K`. -/
def PSLe (Q Q' : ℕ → ℕ) (D : ℕ) : Prop := ∀ K, ∑ i ∈ Finset.range K, g Q Q' i ≤ D

lemma psle_same (Q1 Q2 R1 R2 : ℕ → ℕ) (a a' D : ℕ)
    (h : ∀ i, g R1 R2 i + (if i = a' then 1 else 0) ≤ g Q1 Q2 i + (if i = a then 1 else 0))
    (hQ : PSLe Q1 Q2 D) : PSLe R1 R2 D := by
  intro K
  set K' := K + a + a' + 1
  have hs := Finset.sum_le_sum (s := Finset.range K') (fun i _ => h i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq'] at hs
  have h1 : a ∈ Finset.range K' := by rw [Finset.mem_range]; omega
  have h2 : a' ∈ Finset.range K' := by rw [Finset.mem_range]; omega
  rw [if_pos h1, if_pos h2] at hs
  have hmono : ∑ i ∈ Finset.range K, g R1 R2 i ≤ ∑ i ∈ Finset.range K', g R1 R2 i :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have := hQ K'
  omega

lemma psle_diff (Q1 Q2 R1 R2 : ℕ → ℕ) (a a' D : ℕ)
    (h : ∀ i, g R1 R2 i ≤ g Q1 Q2 i + (if i = a then 1 else 0) + (if i = a' then 1 else 0))
    (hQ : PSLe Q1 Q2 D) : PSLe R1 R2 (D + 2) := by
  intro K
  have hs := Finset.sum_le_sum (s := Finset.range K) (fun i _ => h i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq'] at hs
  have := hQ K
  split_ifs at hs <;> omega

lemma depart_same (N : ℕ) (b : ℕ∞) (x y : ℕ → ℕ) (hx : IsOccupancy N b x)
    (hy : IsOccupancy N b y) (k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) (D : ℕ)
    (hD : PSLe x y D) : PSLe (depart N x k) (depart N y k) D := by
  have hlx := le_orderedLen_iff N b x hx k hk1 hkN
  have hly := le_orderedLen_iff N b y hy k hk1 hkN
  have rx := depart_apply N x k
  have ry := depart_apply N y k
  obtain ⟨a, ha⟩ : ∃ a, orderedLen N x k = a := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a', orderedLen N y k = a' := ⟨_, rfl⟩
  rw [ha] at rx hlx
  rw [ha'] at ry hly
  have fx := (hlx a).mp le_rfl
  have fy := (hly a').mp le_rfl
  rcases lt_trichotomy a a' with hlt | heq | hgt
  · have c1 : ¬ N + 1 ≤ x a' + k := fun h => by have := (hlx a').mpr h; omega
    apply psle_same _ _ _ _ a a' D _ hD
    intro i
    unfold g
    rw [rx, ry]
    by_cases hi : i = a'
    · subst hi; split_ifs <;> omega
    · split_ifs <;> omega
  · subst heq
    apply psle_same _ _ _ _ 1 1 D _ hD
    intro i
    unfold g
    rw [rx, ry]
    split_ifs <;> omega
  · have c1 : ¬ N + 1 ≤ y a + k := fun h => by have := (hly a).mpr h; omega
    apply psle_same _ _ _ _ a' a D _ hD
    intro i
    unfold g
    rw [rx, ry]
    by_cases hi : i = a
    · subst hi; split_ifs <;> omega
    · split_ifs <;> omega

lemma arrive_same (N : ℕ) (b : ℕ∞) (x y : ℕ → ℕ) (hx : IsOccupancy N b x)
    (hy : IsOccupancy N b y) (c : ℕ) (hc1 : 1 ≤ c) (hcN : c ≤ N) (D : ℕ)
    (hD : PSLe x y D) : PSLe (arrive b N x c) (arrive b N y c) D := by
  have hlx := le_orderedLen_iff N b x hx c hc1 hcN
  have hly := le_orderedLen_iff N b y hy c hc1 hcN
  have bx := orderedLen_le_b N b x hx c hc1 hcN
  have bY := orderedLen_le_b N b y hy c hc1 hcN
  have rx := arrive_apply b N x c
  have ry := arrive_apply b N y c
  obtain ⟨a, ha⟩ : ∃ a, orderedLen N x c = a := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a', orderedLen N y c = a' := ⟨_, rfl⟩
  rw [ha] at rx hlx bx
  rw [ha'] at ry hly bY
  rcases lt_trichotomy a a' with hlt | heq | hgt
  · have c1 : ¬ N + 1 ≤ x (a + 1) + c := fun h => by have := (hlx (a + 1)).mpr h; omega
    have c2 := (hly (a + 1)).mp (by omega)
    have hab : ((a : ℕ) : ℕ∞) < b :=
      lt_of_lt_of_le (by exact_mod_cast hlt) bY
    apply psle_same _ _ _ _ (a' + 1) (a + 1) D _ hD
    intro i
    unfold g
    rw [rx, ry]
    by_cases hi : i = a + 1
    · subst hi; simp only [hab, true_and, if_true]; split_ifs <;> omega
    · split_ifs <;> omega
  · subst heq
    apply psle_same _ _ _ _ 1 1 D _ hD
    intro i
    unfold g
    rw [rx, ry]
    split_ifs <;> omega
  · have c1 : ¬ N + 1 ≤ y (a' + 1) + c := fun h => by have := (hly (a' + 1)).mpr h; omega
    have c2 := (hlx (a' + 1)).mp (by omega)
    have hab : ((a' : ℕ) : ℕ∞) < b :=
      lt_of_lt_of_le (by exact_mod_cast hgt) bx
    apply psle_same _ _ _ _ (a + 1) (a' + 1) D _ hD
    intro i
    unfold g
    rw [rx, ry]
    by_cases hi : i = a' + 1
    · subst hi; simp only [hab, true_and, if_true]; split_ifs <;> omega
    · split_ifs <;> omega

lemma arrive_diff (N : ℕ) (b : ℕ∞) (x y : ℕ → ℕ) (c c' D : ℕ) (hD : PSLe x y D) :
    PSLe (arrive b N x c) (arrive b N y c') (D + 2) := by
  apply psle_diff _ _ _ _ (orderedLen N x c + 1) (orderedLen N y c' + 1) D _ hD
  intro i
  unfold g
  rw [arrive_apply, arrive_apply]
  split_ifs <;> omega

/-- Valid marks up to event `n`. -/
def ValidUpTo (N : ℕ) (pos₁ pos₂ : Mark → ℕ) (M : ℕ → Mark) (n : ℕ) : Prop :=
  ∀ r, 1 ≤ r → r ≤ n → ((M r).arrival = true → 1 ≤ pos₁ (M r) ∧ pos₁ (M r) ≤ N ∧
      1 ≤ pos₂ (M r) ∧ pos₂ (M r) ≤ N) ∧
    ((M r).arrival = false → 1 ≤ (M r).pos ∧ (M r).pos ≤ N)

lemma main (N : ℕ) (b : ℕ∞) (pos₁ pos₂ : Mark → ℕ) (Q₀ : ℕ → ℕ)
    (hQ₀ : IsOccupancy N b Q₀) (M : ℕ → Mark) (n : ℕ) (hM : ValidUpTo N pos₁ pos₂ M n) :
    IsOccupancy N b (stateAfterRule b N pos₁ Q₀ M n) ∧
    IsOccupancy N b (stateAfterRule b N pos₂ Q₀ M n) ∧
    PSLe (stateAfterRule b N pos₁ Q₀ M n) (stateAfterRule b N pos₂ Q₀ M n)
      (2 * ((Finset.Icc 1 n).filter (fun r => (M r).arrival = true ∧
        pos₁ (M r) ≠ pos₂ (M r))).card) := by
  induction n with
  | zero =>
    refine ⟨hQ₀, hQ₀, ?_⟩
    intro K
    simp [stateAfterRule, g]
  | succ n ih =>
    have hM' : ValidUpTo N pos₁ pos₂ M n := fun r h1 h2 => hM r h1 (by omega)
    obtain ⟨o1, o2, hd⟩ := ih hM'
    obtain ⟨hv1, hv2⟩ := hM (n + 1) (by omega) le_rfl
    set x := stateAfterRule b N pos₁ Q₀ M n with hx
    set y := stateAfterRule b N pos₂ Q₀ M n with hy
    have e1 : stateAfterRule b N pos₁ Q₀ M (n + 1) = stepRule b N pos₁ x (M (n + 1)) := rfl
    have e2 : stateAfterRule b N pos₂ Q₀ M (n + 1) = stepRule b N pos₂ y (M (n + 1)) := rfl
    rw [e1, e2]
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext r; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIcc, Finset.filter_insert]
    have hnot : (n + 1) ∉ (Finset.Icc 1 n).filter (fun r => (M r).arrival = true ∧
        pos₁ (M r) ≠ pos₂ (M r)) := by simp
    unfold stepRule
    cases harr : (M (n + 1)).arrival
    · obtain ⟨u1, u2⟩ := hv2 harr
      simp only [Bool.false_eq_true, if_false, false_and]
      exact ⟨occ_depart N b x o1 _ u1 u2, occ_depart N b y o2 _ u1 u2,
        depart_same N b x y o1 o2 _ u1 u2 _ hd⟩
    · obtain ⟨p1, p1', p2, p2'⟩ := hv1 harr
      simp only [if_true, true_and]
      refine ⟨occ_arrive N b x o1 _ p1 p1', occ_arrive N b y o2 _ p2 p2', ?_⟩
      by_cases hc : pos₁ (M (n + 1)) = pos₂ (M (n + 1))
      · rw [if_neg (fun h => h hc), hc]
        exact arrive_same N b x y o1 o2 _ p2 p2' _ hd
      · rw [if_pos hc, Finset.card_insert_of_notMem hnot]
        have := arrive_diff N b x y (pos₁ (M (n + 1))) (pos₂ (M (n + 1))) _ hd
        convert this using 1
        ring

lemma l1dist_eq (Q Q' : ℕ → ℕ) :
    PowerOfDUniversality.Fluid.l1dist (fun i => (Q i : ℝ)) (fun i => (Q' i : ℝ)) =
      ∑' i, ((g Q Q' i : ℕ) : ℝ≥0∞) := by
  unfold PowerOfDUniversality.Fluid.l1dist
  congr 1
  funext i
  show ENNReal.ofReal |(Q i : ℝ) - Q' i| = ((Q i - Q' i + (Q' i - Q i) : ℕ) : ℝ≥0∞)
  rcases le_total (Q i) (Q' i) with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h)), ← Nat.cast_sub h,
      ENNReal.ofReal_natCast]
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h)), Nat.sub_eq_zero_of_le h, add_zero,
      ← Nat.cast_sub h, ENNReal.ofReal_natCast]

lemma tsum_le_of_psle (Q Q' : ℕ → ℕ) (D : ℕ) (h : PSLe Q Q' D) :
    ∑' i, ((g Q Q' i : ℕ) : ℝ≥0∞) ≤ D := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun K => ?_
  rw [← Nat.cast_sum]
  exact_mod_cast h K


lemma main_gen (N : ℕ) (b : ℕ∞) (pos₁ pos₂ : Mark → ℕ) (Q₁ Q₂ : ℕ → ℕ)
    (hQ₁ : IsOccupancy N b Q₁) (hQ₂ : IsOccupancy N b Q₂) (M : ℕ → Mark) (n : ℕ)
    (hM : ValidUpTo N pos₁ pos₂ M n) (D : ℕ) (hD0 : PSLe Q₁ Q₂ D) :
    IsOccupancy N b (stateAfterRule b N pos₁ Q₁ M n) ∧
    IsOccupancy N b (stateAfterRule b N pos₂ Q₂ M n) ∧
    PSLe (stateAfterRule b N pos₁ Q₁ M n) (stateAfterRule b N pos₂ Q₂ M n)
      (D + 2 * ((Finset.Icc 1 n).filter (fun r => (M r).arrival = true ∧
        pos₁ (M r) ≠ pos₂ (M r))).card) := by
  induction n with
  | zero =>
    refine ⟨hQ₁, hQ₂, ?_⟩
    simpa [stateAfterRule] using hD0
  | succ n ih =>
    have hM' : ValidUpTo N pos₁ pos₂ M n := fun r h1 h2 => hM r h1 (by omega)
    obtain ⟨o1, o2, hd⟩ := ih hM'
    obtain ⟨hv1, hv2⟩ := hM (n + 1) (by omega) le_rfl
    set x := stateAfterRule b N pos₁ Q₁ M n with hx
    set y := stateAfterRule b N pos₂ Q₂ M n with hy
    have e1 : stateAfterRule b N pos₁ Q₁ M (n + 1) = stepRule b N pos₁ x (M (n + 1)) := rfl
    have e2 : stateAfterRule b N pos₂ Q₂ M (n + 1) = stepRule b N pos₂ y (M (n + 1)) := rfl
    rw [e1, e2]
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext r; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIcc, Finset.filter_insert]
    have hnot : (n + 1) ∉ (Finset.Icc 1 n).filter (fun r => (M r).arrival = true ∧
        pos₁ (M r) ≠ pos₂ (M r)) := by simp
    unfold stepRule
    cases harr : (M (n + 1)).arrival
    · obtain ⟨u1, u2⟩ := hv2 harr
      simp only [Bool.false_eq_true, if_false, false_and]
      exact ⟨occ_depart N b x o1 _ u1 u2, occ_depart N b y o2 _ u1 u2,
        depart_same N b x y o1 o2 _ u1 u2 _ hd⟩
    · obtain ⟨p1, p1', p2, p2'⟩ := hv1 harr
      simp only [if_true, true_and]
      refine ⟨occ_arrive N b x o1 _ p1 p1', occ_arrive N b y o2 _ p2 p2', ?_⟩
      by_cases hc : pos₁ (M (n + 1)) = pos₂ (M (n + 1))
      · rw [if_neg (fun h => h hc), hc]
        exact arrive_same N b x y o1 o2 _ p2 p2' _ hd
      · rw [if_pos hc, Finset.card_insert_of_notMem hnot]
        have := arrive_diff N b x y (pos₁ (M (n + 1))) (pos₂ (M (n + 1))) _ hd
        convert this using 1
        ring

/-- For occupancy states the partial sums are bounded by the full (finite) sum. -/
lemma psle_init (N : ℕ) (b : ℕ∞) (Q₁ Q₂ : ℕ → ℕ) (hQ₁ : IsOccupancy N b Q₁)
    (hQ₂ : IsOccupancy N b Q₂) :
    ∃ D : ℕ, PSLe Q₁ Q₂ D ∧ ∑' i, ((g Q₁ Q₂ i : ℕ) : ℝ≥0∞) = D := by
  obtain ⟨M1, hM1⟩ := hQ₁.2.2.2
  obtain ⟨M2, hM2⟩ := hQ₂.2.2.2
  set L := M1 + M2
  have hz : ∀ i, L ≤ i → g Q₁ Q₂ i = 0 := by
    intro i hi
    unfold g
    rw [hM1 i (by omega), hM2 i (by omega)]
  refine ⟨∑ i ∈ Finset.range L, g Q₁ Q₂ i, ?_, ?_⟩
  · intro K
    rcases le_total K L with h | h
    · exact Finset.sum_le_sum_of_subset (Finset.range_mono h)
    · rw [← Finset.sum_range_add_sum_Ico _ h]
      rw [Finset.sum_eq_zero (fun i hi => hz i (Finset.mem_Ico.mp hi).1)]
      simp
  · rw [tsum_eq_sum (s := Finset.range L)]
    · push_cast; rfl
    · intro i hi
      rw [Finset.mem_range, not_lt] at hi
      simp [hz i hi]

end PowerOfDUniversality.Diffusion.Prop35G

open PowerOfDUniversality.Diffusion PowerOfDUniversality.Diffusion.Prop35G

theorem solution (N : ℕ) (b : ℕ∞) (pos₁ pos₂ : Mark → ℕ) (Q₁ Q₂ : ℕ → ℕ)
    (hQ₁ : IsOccupancy N b Q₁) (hQ₂ : IsOccupancy N b Q₂) (M : ℕ → Mark) (n : ℕ)
    (hM : ∀ r, 1 ≤ r → r ≤ n →
      ((M r).arrival = true → 1 ≤ pos₁ (M r) ∧ pos₁ (M r) ≤ N ∧
        1 ≤ pos₂ (M r) ∧ pos₂ (M r) ≤ N) ∧
      ((M r).arrival = false → 1 ≤ (M r).pos ∧ (M r).pos ≤ N)) :
    PowerOfDUniversality.Fluid.l1dist (fun i => (stateAfterRule b N pos₁ Q₁ M n i : ℝ))
        (fun i => (stateAfterRule b N pos₂ Q₂ M n i : ℝ)) ≤
      PowerOfDUniversality.Fluid.l1dist (fun i => (Q₁ i : ℝ)) (fun i => (Q₂ i : ℝ)) +
      2 * (((Finset.Icc 1 n).filter (fun r => (M r).arrival = true ∧
        pos₁ (M r) ≠ pos₂ (M r))).card : ℝ≥0∞) := by
  obtain ⟨D, hD, hDeq⟩ := psle_init N b Q₁ Q₂ hQ₁ hQ₂
  rw [l1dist_eq, l1dist_eq, hDeq]
  have := tsum_le_of_psle _ _ _ (main_gen N b pos₁ pos₂ Q₁ Q₂ hQ₁ hQ₂ M n hM D hD).2.2
  calc _ ≤ _ := this
    _ = _ := by push_cast; ring
