-- Prove2me | solution 1 for TwoChoicesSuffice.KOut.lemma_14
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-08T14:34:03.948331+00:00
-- url     : https://prove2.me/submissions/dc5e81f4-ebcf-4460-a305-002e65c28e76

import Mathlib
import Definitions.hex_64.hex_d3.Def_TwoChoicesSuffice_KOut_Sampling
import Definitions.hex_03.hex_c2.Def_TwoChoicesSuffice_KOut_Coloring

open scoped Classical

namespace TwoChoicesSuffice.KOut

private lemma prefixGraph_one_adj {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : ∀ v, ∃ w, G.Adj v w) (σ : V → Fin 2 → V) (hσ : σ ∈ outcomes G 2) (u w : V) :
    (prefixGraph G σ 1).Adj u w ↔ σ u 0 = w ∨ σ w 0 = u := by
  simp only [prefixGraph, choiceGraph]
  have hadj_of : ∀ x, G.Adj x (σ x 0) := by
    intro x
    simp only [outcomes, Fintype.mem_piFinset] at hσ
    have hx := hσ x 0
    unfold choiceSet at hx
    obtain ⟨y, hy⟩ := hG x
    have hne : (Finset.univ.filter (G.Adj x)).Nonempty :=
      ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩⟩
    rw [if_pos hne] at hx
    exact (Finset.mem_filter.1 hx).2
  constructor
  · rintro ⟨_, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
    · have hi0 : i = 0 := Fin.ext (by omega)
      exact Or.inl (hi0 ▸ heq)
    · have hi0 : i = 0 := Fin.ext (by omega)
      exact Or.inr (hi0 ▸ heq)
  · rintro (rfl | rfl)
    · exact ⟨hadj_of u, Or.inl ⟨0, by decide, rfl⟩⟩
    · exact ⟨(hadj_of w).symm, Or.inr ⟨0, by decide, rfl⟩⟩

private lemma properColorings_prefixOne_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : ∀ v, ∃ w, G.Adj v w) (σ : V → Fin 2 → V) (hσ : σ ∈ outcomes G 2) (q : ℕ) :
    properColorings q (prefixGraph G σ 1) =
      Finset.univ.filter fun c : V → Fin q => ∀ v, c v ≠ c (σ v 0) := by
  ext c
  simp only [properColorings, Finset.mem_filter, Finset.mem_univ, true_and,
    prefixGraph_one_adj G hG σ hσ]
  constructor
  · intro h v
    exact h v (σ v 0) (Or.inl rfl)
  · intro h u w huw
    rcases huw with rfl | rfl
    · exact h u
    · exact (h w).symm

private noncomputable def validOn {V : Type*} [Fintype V] (f : V → V) (q : ℕ) [NeZero q]
    (S : Finset V) : Finset (V → Fin q) :=
  Finset.univ.filter fun c => (∀ v ∈ S, c v ≠ c (f v)) ∧ (∀ v ∉ S, c v = 0)

private lemma validOn_insert {V : Type*} [Fintype V] (f : V → V) (q : ℕ) [NeZero q]
    {S : Finset V} (hS : ∀ u ∈ S, f u ∈ S) {v : V} (hvS : v ∉ S) (hfv : f v ∈ S) :
    (validOn f q (insert v S)).card = (q - 1) * (validOn f q S).card := by
  let T : Finset (Σ _ : V → Fin q, Fin q) :=
    (validOn f q S).sigma (fun c => Finset.univ.erase (c (f v)))
  have hT_card : T.card = (q - 1) * (validOn f q S).card := by
    rw [Finset.card_sigma]
    have hconst : ∀ c ∈ validOn f q S, (Finset.univ.erase (c (f v))).card = q - 1 := by
      intro c _
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hT_card]
  refine Finset.card_bij (fun c _ => ⟨Function.update c v 0, c v⟩) ?_ ?_ ?_
  · intro c hc
    simp only [validOn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hc
    simp only [T, Finset.mem_sigma, validOn, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_erase, ne_eq, and_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro u hu
      have huv : u ≠ v := fun h => hvS (h ▸ hu)
      have hfu : f u ≠ v := fun h => hvS (h ▸ hS u hu)
      rw [Function.update_of_ne huv, Function.update_of_ne hfu]
      exact hc.1 u (Or.inr hu)
    · intro u hu
      by_cases huv : u = v
      · simp [huv]
      · rw [Function.update_of_ne huv]
        exact hc.2 u (by simp [hu, huv])
    · have hfv_ne : f v ≠ v := fun h => hvS (h ▸ hfv)
      have h1 := hc.1 v (Or.inl rfl)
      rwa [Function.update_of_ne hfv_ne]
  · intro c₁ _ c₂ _ h
    funext u
    by_cases huv : u = v
    · subst huv
      have hs := congr_arg Sigma.snd h
      simpa using hs
    · have hf := congr_fun (congr_arg Sigma.fst h) u
      simpa [Function.update_of_ne huv] using hf
  · rintro ⟨c'', x⟩ hp
    simp only [T, Finset.mem_sigma, validOn, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_erase, ne_eq, and_true] at hp
    rcases hp with ⟨⟨hc1, hc2⟩, hx⟩
    refine ⟨Function.update c'' v x, ?_, ?_⟩
    · simp only [validOn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro u (rfl | hu)
        · have hfu : f u ≠ u := fun h => hvS (h ▸ hfv)
          rw [Function.update_self, Function.update_of_ne hfu]
          exact hx
        · have huv : u ≠ v := fun h => hvS (h ▸ hu)
          have hfu : f u ≠ v := fun h => hvS (h ▸ hS u hu)
          rw [Function.update_of_ne huv, Function.update_of_ne hfu]
          exact hc1 u hu
      · intro u hu
        have huv : u ≠ v := fun h => hu (Or.inl h)
        have huS : u ∉ S := fun h => hu (Or.inr h)
        rw [Function.update_of_ne huv]
        exact hc2 u huS
    · refine Sigma.ext ?_ (heq_of_eq (by simp))
      funext u
      by_cases huv : u = v
      · subst huv; simp [hc2 u hvS]
      · simp [Function.update_of_ne huv]

private lemma validOn_union_disjoint {V : Type*} [Fintype V] (f : V → V) (q : ℕ) [NeZero q]
    {A B : Finset V} (hAB : Disjoint A B) (hfA : ∀ u ∈ A, f u ∈ A) (hfB : ∀ u ∈ B, f u ∈ B) :
    (validOn f q (A ∪ B)).card = (validOn f q A).card * (validOn f q B).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij
    (fun c _ => (fun u => if u ∈ A then c u else 0, fun u => if u ∈ B then c u else 0)) ?_ ?_ ?_
  · intro c hc
    simp only [validOn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hc
    simp only [Finset.mem_product, validOn, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro u hu
      simp only [hu, ↓reduceIte, hfA u hu]
      exact hc.1 u (Or.inl hu)
    · intro u hu; simp [hu]
    · intro u hu
      simp only [hu, ↓reduceIte, hfB u hu]
      exact hc.1 u (Or.inr hu)
    · intro u hu; simp [hu]
  · intro c₁ hc₁ c₂ hc₂ h
    simp only [validOn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hc₁ hc₂
    funext u
    by_cases huA : u ∈ A
    · have := congr_fun (congr_arg Prod.fst h) u
      simpa [huA] using this
    · by_cases huB : u ∈ B
      · have := congr_fun (congr_arg Prod.snd h) u
        simpa [huB] using this
      · rw [hc₁.2 u (by simp [huA, huB]), hc₂.2 u (by simp [huA, huB])]
  · rintro ⟨c₁, c₂⟩ hp
    simp only [Finset.mem_product, validOn, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨fun u => if u ∈ A then c₁ u else c₂ u, ?_, ?_⟩
    · simp only [validOn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro u (hu | hu)
        · simp only [hu, ↓reduceIte, hfA u hu]
          exact hp.1.1 u hu
        · have huA : u ∉ A := Finset.disjoint_right.1 hAB hu
          have hfuA : f u ∉ A := Finset.disjoint_right.1 hAB (hfB u hu)
          simp only [huA, hfuA, ↓reduceIte]
          exact hp.2.1 u hu
      · intro u hu
        have huA : u ∉ A := fun h => hu (Or.inl h)
        have huB : u ∉ B := fun h => hu (Or.inr h)
        simp [huA, hp.2.2 u huB]
    · ext u
      · by_cases huA : u ∈ A
        · simp [huA]
        · simp [huA, hp.1.2 u huA]
      · by_cases huB : u ∈ B
        · have huA : u ∉ A := Finset.disjoint_right.1 hAB huB
          simp [huA, huB]
        · simp [huB, hp.2.2 u huB]

private noncomputable def pathSame (q m : ℕ) [NeZero q] : ℕ :=
  (Finset.univ.filter fun c : Fin (m + 1) → Fin q =>
    c 0 = 0 ∧ c ⟨m, Nat.lt_succ_self m⟩ = 0 ∧
      ∀ i : Fin m, c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).card

private noncomputable def pathDiff (q m : ℕ) [NeZero q] : ℕ :=
  (Finset.univ.filter fun c : Fin (m + 1) → Fin q =>
    c 0 = 0 ∧ c ⟨m, Nat.lt_succ_self m⟩ ≠ 0 ∧
      ∀ i : Fin m, c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).card

private noncomputable def pathTotal (q m : ℕ) [NeZero q] : ℕ :=
  (Finset.univ.filter fun c : Fin (m + 1) → Fin q =>
    c 0 = 0 ∧
      ∀ i : Fin m, c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).card

private lemma pathTotal_eq (q m : ℕ) [NeZero q] : pathTotal q m = (q - 1) ^ m := by
  induction m with
  | zero =>
    have h1 : (Finset.univ.filter fun c : Fin 1 → Fin q =>
        c 0 = 0 ∧ ∀ i : Fin 0, c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠
          c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = {fun _ => 0} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hc; funext i; fin_cases i; exact hc.1
      · rintro rfl; exact ⟨rfl, fun i => Fin.elim0 i⟩
    unfold pathTotal
    rw [h1, Finset.card_singleton, pow_zero]
  | succ m ih =>
    let S_m : Finset (Fin (m + 1) → Fin q) :=
      Finset.univ.filter fun c : Fin (m + 1) → Fin q =>
        c 0 = 0 ∧ ∀ i : Fin m, c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠
          c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    let T : Finset (Σ _ : Fin (m + 1) → Fin q, Fin q) :=
      S_m.sigma fun c => Finset.univ.erase (c ⟨m, Nat.lt_succ_self m⟩)
    have hT : T.card = (q - 1) * pathTotal q m := by
      unfold pathTotal
      rw [Finset.card_sigma]
      have hconst : ∀ c ∈ S_m, (Finset.univ.erase (c ⟨m, Nat.lt_succ_self m⟩)).card = q - 1 := by
        intro c _; rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [pow_succ', ← ih, ← hT]
    unfold pathTotal
    refine Finset.card_bij
      (fun c _ => ⟨fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, c ⟨m + 1, Nat.lt_succ_self _⟩⟩)
      ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp only [T, Finset.mem_sigma, S_m, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, ne_eq, and_true]
      refine ⟨⟨hc.1, fun i => hc.2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩⟩, ?_⟩
      exact (hc.2 ⟨m, Nat.lt_succ_self m⟩).symm
    · intro c₁ _ c₂ _ h
      funext i
      by_cases hi : i.val < m + 1
      · have hf := congr_fun (congr_arg Sigma.fst h) ⟨i.val, hi⟩
        simpa using hf
      · have him : i = ⟨m + 1, Nat.lt_succ_self _⟩ := Fin.ext (by simp; omega)
        subst him
        exact congr_arg Sigma.snd h
    · rintro ⟨c', x⟩ hp
      simp only [T, Finset.mem_sigma, S_m, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, ne_eq, and_true] at hp
      rcases hp with ⟨⟨hc0, hci⟩, hx⟩
      let c : Fin (m + 2) → Fin q := fun i =>
        if hi : i.val < m + 1 then c' ⟨i.val, hi⟩ else x
      refine ⟨c, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · simp [c, hc0]
        · intro i
          by_cases him : i.val < m
          · simp only [c, Nat.lt_succ_of_lt him, ↓reduceDIte, Nat.succ_lt_succ him]
            exact hci ⟨i.val, him⟩
          · have him_eq : i.val = m := by omega
            simp only [c, show i.val < m + 1 by omega, ↓reduceDIte,
              show ¬ (i.val + 1 < m + 1) by omega]
            rw [show (⟨i.val, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ from Fin.ext him_eq]
            exact Ne.symm hx
      · refine Sigma.ext ?_ (heq_of_eq (by simp [c]))
        funext i
        dsimp only [c]
        rw [dif_pos i.isLt]

private lemma pathSame_add_pathDiff (q m : ℕ) [NeZero q] :
    pathSame q m + pathDiff q m = (q - 1) ^ m := by
  rw [← pathTotal_eq q m]
  unfold pathSame pathDiff pathTotal
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext c
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  · rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
    exact hc2.2.1 hc1.2.1

private lemma pathSame_succ (q m : ℕ) [NeZero q] :
    pathSame q (m + 1) = pathDiff q m := by
  unfold pathSame pathDiff
  refine Finset.card_bij
    (fun c _ => fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hc.1, ?_, ?_⟩
    · intro heq
      have hlast := hc.2.2 ⟨m, Nat.lt_succ_self m⟩
      dsimp only at heq hlast
      rw [heq, hc.2.1] at hlast
      exact hlast rfl
    · intro i
      exact hc.2.2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  · intro c₁ hc₁ c₂ hc₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    funext i
    by_cases hi : i.val < m + 1
    · exact congr_fun h ⟨i.val, hi⟩
    · have him : i = ⟨m + 1, Nat.lt_succ_self _⟩ := Fin.ext (by simp; omega)
      subst him
      rw [hc₁.2.1, hc₂.2.1]
  · intro c' hc'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc'
    let c : Fin (m + 2) → Fin q := fun i =>
      if hi : i.val < m + 1 then c' ⟨i.val, hi⟩ else 0
    refine ⟨c, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by simp [c, hc'.1], by simp [c], ?_⟩
      intro i
      by_cases him : i.val < m
      · simp only [c, Nat.lt_succ_of_lt him, ↓reduceDIte, Nat.succ_lt_succ him]
        exact hc'.2.2 ⟨i.val, him⟩
      · have him_eq : i.val = m := by omega
        simp only [c, show i.val < m + 1 by omega, ↓reduceDIte,
          show ¬ (i.val + 1 < m + 1) by omega]
        rw [show (⟨i.val, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ from Fin.ext him_eq]
        exact hc'.2.1
    · funext i
      dsimp only [c]
      rw [dif_pos i.isLt]

private lemma pathSame_formula (q m : ℕ) [NeZero q] (hq : 2 ≤ q) :
    (q : ℝ) * (pathSame q m : ℝ) =
      ((q : ℝ) - 1) ^ m + (-1 : ℝ) ^ m * ((q : ℝ) - 1) := by
  induction m with
  | zero =>
    have h0 : pathSame q 0 = 1 := by
      have hs : (Finset.univ.filter fun c : Fin 1 → Fin q =>
          c 0 = 0 ∧ c ⟨0, Nat.lt_succ_self 0⟩ = 0 ∧
            ∀ i : Fin 0, c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠
              c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = {fun _ => 0} := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hc; funext i; fin_cases i; exact hc.1
        · rintro rfl; exact ⟨rfl, rfl, fun i => Fin.elim0 i⟩
      unfold pathSame
      rw [hs, Finset.card_singleton]
    rw [h0, Nat.cast_one, mul_one, pow_zero, pow_zero, one_mul]
    ring
  | succ m ih =>
    have hsum := pathSame_add_pathDiff q m
    rw [← pathSame_succ q m] at hsum
    have hle : pathSame q m ≤ (q - 1) ^ m := by omega
    have hsub : (pathSame q (m + 1) : ℝ) = ((q : ℝ) - 1) ^ m - (pathSame q m : ℝ) := by
      have h1 : pathSame q (m + 1) = (q - 1) ^ m - pathSame q m := by omega
      rw [h1, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    rw [hsub, mul_sub, ih]
    rw [pow_succ', pow_succ']
    ring

private lemma iterate_mem_cycleOf {V : Type*} (f : V → V) {v : V}
    (_hv : v ∈ Function.periodicPts f) (m : ℕ) :
    f^[m] v ∈ cycleOf f v := by
  unfold cycleOf
  have hpos : 0 < Function.minimalPeriod f v := by
    obtain ⟨p, hp, hpt⟩ := _hv
    exact Function.IsPeriodicPt.minimalPeriod_pos hp hpt
  have hm := Nat.mod_lt m hpos
  refine Finset.mem_image.2 ⟨m % Function.minimalPeriod f v, Finset.mem_range.2 hm, ?_⟩
  exact Function.iterate_mod_minimalPeriod_eq

private lemma cycleOf_card {V : Type*} [Fintype V] (f : V → V) {v : V}
    (hv : v ∈ Function.periodicPts f) :
    (cycleOf f v).card = Function.minimalPeriod f v := by
  unfold cycleOf
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_range _
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    exact Function.iterate_injOn_Iio_minimalPeriod ha hb hab

private lemma cycleOf_closed {V : Type*} [Fintype V] (f : V → V) {v : V}
    (hv : v ∈ Function.periodicPts f) :
    ∀ u ∈ cycleOf f v, f u ∈ cycleOf f v := by
  intro u hu
  unfold cycleOf at hu
  rcases Finset.mem_image.1 hu with ⟨m, _, rfl⟩
  rw [← Function.iterate_succ_apply' f m v]
  exact iterate_mem_cycleOf f hv (m + 1)

private lemma cycleOf_eq_of_mem {V : Type*} [Fintype V] (f : V → V) {u v : V}
    (hu : u ∈ Function.periodicPts f) (hv : v ∈ Function.periodicPts f)
    (hmem : u ∈ cycleOf f v) :
    cycleOf f u = cycleOf f v := by
  unfold cycleOf at hmem
  rcases Finset.mem_image.1 hmem with ⟨m, _, rfl⟩
  have hper : ∀ x, x ∈ cycleOf f (f^[m] v) → x ∈ cycleOf f v := by
    intro x hx
    unfold cycleOf at hx
    rcases Finset.mem_image.1 hx with ⟨k, _, rfl⟩
    rw [← Function.iterate_add_apply f k m v]
    exact iterate_mem_cycleOf f hv (k + m)
  apply Finset.Subset.antisymm
  · exact hper
  · intro x hx
    have hv_in : v ∈ cycleOf f (f^[m] v) := by
      have hpos : 0 < Function.minimalPeriod f v := by
        obtain ⟨p, hp, hpt⟩ := hv
        exact Function.IsPeriodicPt.minimalPeriod_pos hp hpt
      have hmod : f^[Function.minimalPeriod f v] v = v :=
        Function.iterate_minimalPeriod (f := f) (x := v)
      have hmul : ∃ k, k * Function.minimalPeriod f v ≥ m :=
        ⟨m, by nlinarith [hpos]⟩
      obtain ⟨k, hk⟩ := hmul
      have hpow : ∀ r, f^[r * Function.minimalPeriod f v] v = v := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          rw [Nat.succ_mul, Function.iterate_add_apply, hmod, ih]
      have hdiff : f^[k * Function.minimalPeriod f v - m] (f^[m] v) = v := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk, hpow k]
      have hmem_v : f^[k * Function.minimalPeriod f v - m] (f^[m] v) ∈ cycleOf f (f^[m] v) :=
        iterate_mem_cycleOf f hu _
      rwa [hdiff] at hmem_v
    unfold cycleOf at hx
    rcases Finset.mem_image.1 hx with ⟨k, _, rfl⟩
    unfold cycleOf at hv_in
    rcases Finset.mem_image.1 hv_in with ⟨r, _, hr⟩
    have heq : f^[k] v = f^[k + r] (f^[m] v) := by
      rw [Function.iterate_add_apply, hr]
    rw [heq]
    exact iterate_mem_cycleOf f hu (k + r)

private lemma validOn_cycle {V : Type*} [Fintype V] (f : V → V) (hf : ∀ x, f x ≠ x)
    (q : ℕ) [NeZero q] (hq : 2 ≤ q) {v : V} (hv : v ∈ Function.periodicPts f) :
    ((validOn f q (cycleOf f v)).card : ℝ) =
      ((q : ℝ) - 1) ^ (cycleOf f v).card +
        (-1 : ℝ) ^ (cycleOf f v).card * ((q : ℝ) - 1) := by
  set Q := cycleOf f v
  set ℓ := Function.minimalPeriod f v
  have hQcard : Q.card = ℓ := cycleOf_card f hv
  rw [hQcard]
  have hpos : 0 < ℓ := by
    obtain ⟨p, hp, hpt⟩ := hv
    exact Function.IsPeriodicPt.minimalPeriod_pos hp hpt
  have hℓ2 : 2 ≤ ℓ := by
    by_contra hlt
    have hℓ1 : ℓ = 1 := by omega
    have h1 : f^[ℓ] v = v := Function.iterate_minimalPeriod (f := f) (x := v)
    rw [hℓ1, Function.iterate_one] at h1
    exact hf v h1
  let P_set := Finset.univ.filter fun c : Fin (ℓ + 1) → Fin q =>
    c 0 = 0 ∧ c ⟨ℓ, Nat.lt_succ_self ℓ⟩ = 0 ∧
      ∀ i : Fin ℓ, c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  have hcard_prod : (validOn f q Q).card = q * pathSame q ℓ := by
    have hprod_card :
        ((Finset.univ : Finset (Fin q)) ×ˢ
          (Finset.univ.filter fun c : Fin (ℓ + 1) → Fin q =>
            c 0 = 0 ∧ c ⟨ℓ, Nat.lt_succ_self ℓ⟩ = 0 ∧
              ∀ i : Fin ℓ, c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠
                c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).card = q * pathSame q ℓ := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      rfl
    rw [← hprod_card]
    refine Finset.card_bij
      (fun c _ => (c v, fun i : Fin (ℓ + 1) => c (f^[i.val] v) - c v)) ?_ ?_ ?_
    · intro c hc
      simp only [validOn, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter]
      refine ⟨by simp, ?_, ?_⟩
      · have hper : f^[ℓ] v = v := Function.iterate_minimalPeriod (f := f) (x := v)
        simp [hper]
      · intro i
        have hmem : f^[i.val] v ∈ Q := iterate_mem_cycleOf f hv i.val
        have hne := hc.1 (f^[i.val] v) hmem
        rw [← Function.iterate_succ_apply' f i.val v] at hne
        intro heq
        apply hne
        have := congr_arg (· + c v) heq
        simpa using this
    · intro c₁ hc₁ c₂ hc₂ h
      simp only [validOn, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
      have hx : c₁ v = c₂ v := congr_arg Prod.fst h
      funext u
      by_cases huQ : u ∈ Q
      · dsimp only [Q] at huQ; unfold cycleOf at huQ
        rcases Finset.mem_image.1 huQ with ⟨m, hm, rfl⟩
        rw [Finset.mem_range] at hm
        have hf1 := congr_fun (congr_arg Prod.snd h) ⟨m, Nat.lt_succ_of_lt hm⟩
        dsimp only at hf1
        have := congr_arg (· + c₁ v) hf1
        simpa [hx] using this
      · rw [hc₁.2 u huQ, hc₂.2 u huQ]
    · rintro ⟨x, c'⟩ hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hp
      rcases hp with ⟨hc0, hcℓ, hci⟩
      let g : V → Fin q := fun u =>
        if hu : u ∈ Q then
          let m := Nat.find (Finset.mem_image.1 hu)
          c' ⟨m, Nat.lt_succ_of_lt (Finset.mem_range.1 (Nat.find_spec (Finset.mem_image.1 hu)).1)⟩ + x
        else 0
      have hg_iter : ∀ m (hm : m < ℓ), g (f^[m] v) = c' ⟨m, Nat.lt_succ_of_lt hm⟩ + x := by
        intro m hm
        have hmem : f^[m] v ∈ Q := by
          dsimp only [Q]; unfold cycleOf
          exact Finset.mem_image.2 ⟨m, Finset.mem_range.2 hm, rfl⟩
        simp only [g, hmem, ↓reduceDIte]
        set k := Nat.find (Finset.mem_image.1 hmem)
        have hk := Nat.find_spec (Finset.mem_image.1 hmem)
        rw [Finset.mem_range] at hk
        have hkeq : k = m :=
          Function.iterate_injOn_Iio_minimalPeriod hk.1 hm hk.2
        congr 1; congr 1; exact Fin.ext hkeq
      refine ⟨g, ?_, ?_⟩
      · simp only [validOn, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro u hu
          have hu' := hu
          dsimp only [Q] at hu'; unfold cycleOf at hu'
          rcases Finset.mem_image.1 hu' with ⟨m, hm, rfl⟩
          rw [Finset.mem_range] at hm
          rw [hg_iter m hm, ← Function.iterate_succ_apply' f m v]
          by_cases hm1 : m + 1 < ℓ
          · rw [hg_iter (m + 1) hm1]
            intro heq
            exact hci ⟨m, hm⟩ (by simpa using heq)
          · have hm_eq : m + 1 = ℓ := by omega
            have hper : f^[m + 1] v = v := by
              rw [hm_eq]; exact Function.iterate_minimalPeriod (f := f) (x := v)
            rw [hper, ← Function.iterate_zero_apply f v, hg_iter 0 hpos]
            rw [show (⟨0, Nat.lt_succ_of_lt hpos⟩ : Fin (ℓ + 1)) = 0 from rfl, hc0]
            have hstep := hci ⟨m, hm⟩
            rw [show (⟨m + 1, Nat.succ_lt_succ hm⟩ : Fin (ℓ + 1)) = ⟨ℓ, Nat.lt_succ_self ℓ⟩ from
              Fin.ext hm_eq, hcℓ] at hstep
            intro heq
            exact hstep (by simpa using heq)
        · intro u hu
          simp [g, hu]
      · have hg0 : g v = x := by
          rw [← Function.iterate_zero_apply f v, hg_iter 0 hpos]
          rw [show (⟨0, Nat.lt_succ_of_lt hpos⟩ : Fin (ℓ + 1)) = 0 from rfl, hc0, zero_add]
        ext1
        · exact hg0
        · funext i
          dsimp only
          rw [hg0]
          by_cases hi : i.val < ℓ
          · rw [hg_iter i.val hi]
            simp
          · have hiℓ : i = ⟨ℓ, Nat.lt_succ_self ℓ⟩ := Fin.ext (by simp; omega)
            subst hiℓ
            have hper : f^[ℓ] v = v := Function.iterate_minimalPeriod (f := f) (x := v)
            rw [hper, hg0, sub_self, hcℓ]
  rw [hcard_prod, Nat.cast_mul]
  exact pathSame_formula q ℓ hq

private lemma validOn_univ_eq {V : Type*} [Fintype V] (f : V → V) (q : ℕ) [NeZero q] :
    (validOn f q Finset.univ).card =
      (Finset.univ.filter fun c : V → Fin q => ∀ v, c v ≠ c (f v)).card := by
  congr 1; ext c
  simp [validOn]

private lemma nonperiodic_peeling {V : Type*} [Fintype V] (f : V → V) (q : ℕ) [NeZero q]
    (S : Finset V) (hS : ∀ u ∈ S, f u ∈ S)
    (hP : ∀ v ∈ Function.periodicPts f, v ∈ S) :
    (validOn f q Finset.univ).card =
      (q - 1) ^ (Finset.univ \ S).card * (validOn f q S).card := by
  generalize hk : (Finset.univ \ S).card = k
  induction k generalizing S with
  | zero =>
    have hSU : S = Finset.univ := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hk
      exact Finset.eq_univ_of_forall fun v => hk (Finset.mem_univ v)
    subst hSU
    simp
  | succ k ih =>
    have hne : (Finset.univ \ S).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨x, hx⟩ := hne
    have hxS : x ∉ S := (Finset.mem_sdiff.1 hx).2
    have hhit : ∃ m, f^[m] x ∈ S := by
      obtain ⟨a, b, hab_ne, hab_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun i : Fin (Fintype.card V + 1) => f^[i.val] x) (by simp)
      wlog hlt : a.val < b.val generalizing a b
      · exact this b a hab_ne.symm hab_eq.symm (by omega)
      have hper : f^[b.val - a.val] (f^[a.val] x) = f^[a.val] x := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), hab_eq]
      have hmemP : f^[a.val] x ∈ Function.periodicPts f :=
        ⟨b.val - a.val, by omega, hper⟩
      exact ⟨a.val, hP _ hmemP⟩
    let m := Nat.find hhit
    have hm_spec : f^[m] x ∈ S := Nat.find_spec hhit
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, Function.iterate_zero_apply] at hm_spec
      exact hxS hm_spec
    let v := f^[m - 1] x
    have hvS : v ∉ S := Nat.find_min hhit (by omega)
    have hfv : f v ∈ S := by
      dsimp [v]
      rw [← Function.iterate_succ_apply' f (m - 1) x, show (m - 1).succ = m by omega]
      exact hm_spec
    have hS' : ∀ u ∈ insert v S, f u ∈ insert v S := by
      intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact Finset.mem_insert_of_mem hfv
      · exact Finset.mem_insert_of_mem (hS u hu)
    have hP' : ∀ u ∈ Function.periodicPts f, u ∈ insert v S :=
      fun u hu => Finset.mem_insert_of_mem (hP u hu)
    have hk' : (Finset.univ \ insert v S).card = k := by
      have heq : Finset.univ \ S = insert v (Finset.univ \ insert v S) := by
        ext u
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hu : u ∈ S <;> by_cases huv : u = v <;> simp [hu, huv, hvS]
      have hv_not : v ∉ Finset.univ \ insert v S := by simp
      rw [heq, Finset.card_insert_of_notMem hv_not] at hk
      omega
    rw [ih (insert v S) hS' hP' hk', validOn_insert f q hS hvS hfv, ← mul_assoc, ← pow_succ]

end TwoChoicesSuffice.KOut

open TwoChoicesSuffice.KOut in
theorem solution {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : ∀ v, ∃ w, G.Adj v w)
    (σ : V → Fin 2 → V) (hσ : σ ∈ outcomes G 2) (q : ℕ) (hq : 2 ≤ q) :
    (numColorings q (prefixGraph G σ 1) : ℝ) =
      ((q : ℝ) - 1) ^ Fintype.card V *
        ∏ Q ∈ directedCycles (fun v => σ v 0),
          (1 + (-1 : ℝ) ^ Q.card / ((q : ℝ) - 1) ^ (Q.card - 1)) := by
  have : NeZero q := ⟨by omega⟩
  set f : V → V := fun v => σ v 0
  have hf : ∀ x, f x ≠ x := by
    intro x
    have hadj : (prefixGraph G σ 1).Adj x (f x) :=
      (prefixGraph_one_adj G hG σ hσ x (f x)).2 (Or.inl rfl)
    exact (SimpleGraph.ne_of_adj _ hadj).symm
  unfold numColorings
  rw [properColorings_prefixOne_eq G hG σ hσ q, ← validOn_univ_eq f q]
  set P : Finset V := Finset.univ.filter fun v => v ∈ Function.periodicPts f
  have hP_closed : ∀ u ∈ P, f u ∈ P := by
    intro u hu
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨p, hp, hpt⟩ := hu
    exact ⟨p, hp, Function.IsPeriodicPt.apply hpt⟩
  rw [nonperiodic_peeling f q P hP_closed (fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩)]
  have hiter_per : ∀ {u : V} (hu : u ∈ Function.periodicPts f) (m : ℕ),
      f^[m] u ∈ Function.periodicPts f := by
    intro u hu m
    obtain ⟨p, hp, hpt⟩ := hu
    refine ⟨p, hp, ?_⟩
    change f^[p] (f^[m] u) = f^[m] u
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hpt]
  have hP_eq : P = (directedCycles f).biUnion id := by
    ext v
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, id_eq,
      directedCycles, Finset.mem_image]
    constructor
    · intro hv
      refine ⟨cycleOf f v, ⟨v, hv, rfl⟩, ?_⟩
      rw [← Function.iterate_zero_apply f v]
      exact iterate_mem_cycleOf f hv 0
    · rintro ⟨Q, ⟨u, hu, rfl⟩, hvQ⟩
      unfold cycleOf at hvQ
      rcases Finset.mem_image.1 hvQ with ⟨m, _, rfl⟩
      exact hiter_per hu m
  have hdisj : Set.PairwiseDisjoint (directedCycles f : Set (Finset V)) id := by
    intro Q₁ hQ₁ Q₂ hQ₂ hne
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_coe, directedCycles, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hQ₁ hQ₂
    rcases hQ₁ with ⟨u₁, hu₁, rfl⟩
    rcases hQ₂ with ⟨u₂, hu₂, rfl⟩
    have hx_per : x ∈ Function.periodicPts f := by
      unfold cycleOf at hx₁
      rcases Finset.mem_image.1 hx₁ with ⟨m, _, rfl⟩
      exact hiter_per hu₁ m
    have h1 := cycleOf_eq_of_mem f hx_per hu₁ hx₁
    have h2 := cycleOf_eq_of_mem f hx_per hu₂ hx₂
    exact hne (h1.symm.trans h2)
  have hprod : ∀ D : Finset (Finset V), D ⊆ directedCycles f →
      (validOn f q (D.biUnion id)).card = ∏ Q ∈ D, (validOn f q Q).card := by
    intro D hD
    induction D using Finset.induction with
    | empty =>
      simp only [Finset.biUnion_empty, Finset.prod_empty]
      have he : validOn f q ∅ = {fun _ => 0} := by
        ext c
        simp only [validOn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          IsEmpty.forall_iff, implies_true, Finset.mem_singleton]
        constructor
        · intro hc; funext u; exact hc u (by simp)
        · rintro rfl u _; rfl
      rw [he, Finset.card_singleton]
    | @insert Q D hQD ih =>
      rw [Finset.biUnion_insert, Finset.prod_insert hQD]
      dsimp only [id_eq]
      have hQ_in : Q ∈ directedCycles f := hD (Finset.mem_insert_self Q D)
      have hD_sub : D ⊆ directedCycles f := fun x hx => hD (Finset.mem_insert_of_mem hx)
      have hQ_closed : ∀ u ∈ Q, f u ∈ Q := by
        simp only [directedCycles, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and] at hQ_in
        rcases hQ_in with ⟨v, hv, rfl⟩
        exact cycleOf_closed f hv
      have hD_closed : ∀ u ∈ D.biUnion id, f u ∈ D.biUnion id := by
        intro u hu
        rcases Finset.mem_biUnion.1 hu with ⟨Q', hQ', huQ'⟩
        refine Finset.mem_biUnion.2 ⟨Q', hQ', ?_⟩
        have hQ'_in : Q' ∈ directedCycles f := hD_sub hQ'
        simp only [directedCycles, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and] at hQ'_in
        rcases hQ'_in with ⟨v, hv, rfl⟩
        exact cycleOf_closed f hv u huQ'
      have hdisj_QD : Disjoint Q (D.biUnion id) := by
        rw [Finset.disjoint_biUnion_right]
        intro Q' hQ'
        exact hdisj hQ_in (hD_sub hQ') (fun h => hQD (h ▸ hQ'))
      rw [validOn_union_disjoint f q hdisj_QD hQ_closed hD_closed, ih hD_sub]
  rw [hP_eq, hprod (directedCycles f) Finset.Subset.rfl]
  have hQ_term : ∀ Q ∈ directedCycles f,
      ((validOn f q Q).card : ℝ) =
        ((q : ℝ) - 1) ^ Q.card *
          (1 + (-1 : ℝ) ^ Q.card / ((q : ℝ) - 1) ^ (Q.card - 1)) := by
    intro Q hQ
    simp only [directedCycles, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hQ
    rcases hQ with ⟨v, hv, rfl⟩
    rw [validOn_cycle f hf q hq hv]
    have hcard_pos : 0 < (cycleOf f v).card := by
      rw [cycleOf_card f hv]
      obtain ⟨p, hp, hpt⟩ := hv
      exact Function.IsPeriodicPt.minimalPeriod_pos hp hpt
    have hqm1 : (q : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have hpow : ((q : ℝ) - 1) ^ (cycleOf f v).card =
        ((q : ℝ) - 1) ^ ((cycleOf f v).card - 1) * ((q : ℝ) - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hcard_pos, pow_succ]
    rw [mul_add, mul_one, hpow]
    field_simp [pow_ne_zero _ hqm1]
  push_cast
  rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  rw [Finset.prod_congr rfl hQ_term, Finset.prod_mul_distrib, ← mul_assoc]
  rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
  congr 2
  have hsum_card : ∑ Q ∈ directedCycles f, Q.card = P.card := by
    rw [hP_eq, Finset.card_biUnion hdisj]
    rfl
  rw [← hP_eq, hsum_card]
  rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ P), Finset.card_univ]
