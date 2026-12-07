-- Prove2me | solution 1 for DistortedCondExp.uniqueness_condE
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T17:48:52.421992+00:00
-- url     : https://prove2.me/submissions/cab0a141-2a75-418e-b8c8-3d724ded6ba0

import Mathlib
import Definitions.hex_f3.hex_71.Def_DistortedCondExp_Distortion
import Definitions.hex_cc.hex_c3.Def_DistortedCondExp_Tree
import Definitions.hex_b3.hex_04.Def_DistortedCondExp_Dynamic
import Theorems.hex_4f.hex_f0.Thm_DistortedCondExp_q_mem_Ioo
import Theorems.hex_a9.hex_e0.Thm_DistortedCondExp_lemma_3_3
import Theorems.hex_6d.hex_98.Thm_DistortedCondExp_uniqueness_one_step

open MeasureTheory Set
open DistortedCondExp

private lemma lev_le {N : ℕ} (i : ℕ) (ω : Path N) : lev i ω ≤ i := by
  unfold lev
  calc (Finset.univ.filter fun m : Fin N => (m : ℕ) < i ∧ ω m = true).card
      ≤ (Finset.univ.filter fun m : Fin N => (m : ℕ) < i).card := by
        apply Finset.card_le_card
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        exact hm.1
    _ = ((Finset.univ.filter fun m : Fin N => (m : ℕ) < i).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.range i).card := by
        apply Finset.card_le_card
        intro m hm
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        rcases hm with ⟨k, hk, rfl⟩
        exact Finset.mem_range.mpr hk
    _ = i := Finset.card_range i

private lemma lev_succ {N : ℕ} {i : ℕ} (hi : i < N) (ω : Path N) :
    lev (i + 1) ω = lev i ω + if ω ⟨i, hi⟩ = true then 1 else 0 := by
  unfold lev
  let S := Finset.univ.filter (fun m : Fin N => (m : ℕ) < i ∧ ω m = true)
  let S' := Finset.univ.filter (fun m : Fin N => (m : ℕ) < i + 1 ∧ ω m = true)
  have hnotmem : ⟨i, hi⟩ ∉ S := by simp [S]
  by_cases hω : ω ⟨i, hi⟩ = true
  · rw [if_pos hω]
    have heq : S' = insert ⟨i, hi⟩ S := by
      ext m
      simp only [S', S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hm, hmt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
        · exact Or.inr ⟨hlt, hmt⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨hlt, hmt⟩)
        · exact ⟨Nat.lt_succ_self i, hω⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, hmt⟩
    rw [show S'.card = (insert ⟨i, hi⟩ S).card from congrArg Finset.card heq,
      Finset.card_insert_of_notMem hnotmem]
  · rw [if_neg hω, add_zero]
    have heq : S' = S := by
      ext m
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hm, hmt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
        · exact ⟨hlt, hmt⟩
        · exfalso
          have hm' : m = ⟨i, hi⟩ := Fin.ext heq
          subst hm'
          exact hω hmt
      · rintro ⟨hlt, hmt⟩
        exact ⟨Nat.lt_succ_of_lt hlt, hmt⟩
    exact congrArg Finset.card heq

private lemma lev_congr_histAtom {N : ℕ} {i j : ℕ} (hji : j ≤ i) {ω ω' : Path N}
    (h : ω' ∈ histAtom i ω) : lev j ω' = lev j ω := by
  unfold lev
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hm, hmt⟩
    exact ⟨hm, by rw [← h m (lt_of_lt_of_le hm hji)]; exact hmt⟩
  · rintro ⟨hm, hmt⟩
    exact ⟨hm, by rw [h m (lt_of_lt_of_le hm hji)]; exact hmt⟩

private def prefixWeight {N : ℕ} (r : ℕ → ℕ → ℝ) (i : ℕ) (ω : Path N) : ℝ :=
  ∏ m ∈ Finset.univ.filter (fun m : Fin N => (m : ℕ) < i),
    if ω m = true then r m (lev m ω) else 1 - r m (lev m ω)

private lemma prefixWeight_succ_update {N : ℕ} (r : ℕ → ℕ → ℝ) {i : ℕ} (hi : i < N)
    (ω : Path N) (b : Bool) :
    prefixWeight r (i + 1) (Function.update ω ⟨i, hi⟩ b) =
      (if b = true then r i (lev i ω) else 1 - r i (lev i ω)) * prefixWeight r i ω := by
  unfold prefixWeight
  let S := Finset.univ.filter (fun m : Fin N => (m : ℕ) < i)
  let S' := Finset.univ.filter (fun m : Fin N => (m : ℕ) < i + 1)
  have hS' : S' = insert ⟨i, hi⟩ S := by
    ext m
    simp only [S', S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
      · exact Or.inr hlt
      · exact Or.inl (Fin.ext heq)
    · rintro (rfl | hlt)
      · exact Nat.lt_succ_self i
      · exact Nat.lt_succ_of_lt hlt
  have hnotmem : ⟨i, hi⟩ ∉ S := by simp [S]
  have hmem_ha : Function.update ω ⟨i, hi⟩ b ∈ histAtom i ω := by
    intro m hm
    have hne : m ≠ ⟨i, hi⟩ := fun heq => by have := congrArg Fin.val heq; simp at this; omega
    exact Function.update_of_ne hne b ω
  change (∏ m ∈ S', _) = _
  rw [hS', Finset.prod_insert hnotmem]
  have hlev_i : lev i (Function.update ω ⟨i, hi⟩ b) = lev i ω :=
    lev_congr_histAtom le_rfl hmem_ha
  simp only [Function.update_self, hlev_i]
  congr 1
  apply Finset.prod_congr rfl
  intro m hm
  have hm_lt : (m : ℕ) < i := (Finset.mem_filter.mp hm).2
  have hne : m ≠ ⟨i, hi⟩ := fun heq => by have := congrArg Fin.val heq; simp at this; omega
  have hlev_m : lev m.1 (Function.update ω ⟨i, hi⟩ b) = lev m.1 ω :=
    lev_congr_histAtom (le_of_lt hm_lt) hmem_ha
  simp [Function.update_of_ne hne, hlev_m]

private lemma histAtom_split {N : ℕ} {i : ℕ} (hi : i < N) (ω : Path N) :
    histAtom i ω =
      histAtom (i + 1) (Function.update ω ⟨i, hi⟩ true) ∪
      histAtom (i + 1) (Function.update ω ⟨i, hi⟩ false) := by
  ext ω'
  simp [histAtom]
  constructor
  · intro h
    cases hval : ω' ⟨i, hi⟩
    · right
      intro m hm
      rcases Nat.lt_or_eq_of_le hm with hlt | heq
      · rw [Function.update_of_ne (fun e => by have := congrArg Fin.val e; simp at this; omega)]
        exact h m hlt
      · have hm' : m = ⟨i, hi⟩ := Fin.ext heq
        subst hm'
        simpa using hval
    · left
      intro m hm
      rcases Nat.lt_or_eq_of_le hm with hlt | heq
      · rw [Function.update_of_ne (fun e => by have := congrArg Fin.val e; simp at this; omega)]
        exact h m hlt
      · have hm' : m = ⟨i, hi⟩ := Fin.ext heq
        subst hm'
        simpa using hval
  · rintro (h | h) m hm
    · have := h m (le_of_lt hm)
      rwa [Function.update_of_ne (fun e => by have := congrArg Fin.val e; simp at this; omega)] at this
    · have := h m (le_of_lt hm)
      rwa [Function.update_of_ne (fun e => by have := congrArg Fin.val e; simp at this; omega)] at this

private lemma histAtom_split_disjoint {N : ℕ} {i : ℕ} (hi : i < N) (ω : Path N) :
    Disjoint (histAtom (i + 1) (Function.update ω ⟨i, hi⟩ true))
      (histAtom (i + 1) (Function.update ω ⟨i, hi⟩ false)) := by
  rw [Set.disjoint_left]
  intro ω' h1 h2
  have ht := h1 ⟨i, hi⟩ (Nat.lt_succ_self i)
  have hf := h2 ⟨i, hi⟩ (Nat.lt_succ_self i)
  simp only [Function.update_self] at ht hf
  rw [ht] at hf
  exact Bool.noConfusion hf

private lemma prob_union_disjoint {N : ℕ} (r : ℕ → ℕ → ℝ) {A B : Set (Path N)}
    (hAB : Disjoint A B) : prob r (A ∪ B) = prob r A + prob r B := by
  classical
  unfold prob
  rw [← Finset.sum_union]
  · congr 1
    ext ω
    simp [Finset.mem_union, Finset.mem_filter]
  · rw [Finset.disjoint_left]
    intro ω h1 h2
    exact Set.disjoint_left.mp hAB (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2

private lemma prob_histAtom {N : ℕ} (r : ℕ → ℕ → ℝ) :
    ∀ d, d ≤ N → ∀ ω : Path N, prob r (histAtom (N - d) ω) = prefixWeight r (N - d) ω := by
  intro d
  induction d with
  | zero =>
    intro _ ω
    classical
    simp only [Nat.sub_zero]
    have hha : histAtom N ω = {ω} := by
      ext ω'
      simp only [histAtom, mem_singleton_iff]
      constructor
      · intro h; funext m; exact h m m.2
      · rintro rfl m _; rfl
    have hfilt : Finset.univ.filter (fun m : Fin N => (m : ℕ) < N) = Finset.univ := by
      ext m; simp
    unfold prob prefixWeight
    rw [hha, hfilt]
    simp [Finset.sum_filter, pathWeight]
  | succ d ih =>
    intro hd ω
    have hi : N - (d + 1) < N := by omega
    have hsucc : N - (d + 1) + 1 = N - d := by omega
    rw [histAtom_split hi ω, prob_union_disjoint r (histAtom_split_disjoint hi ω)]
    rw [hsucc, ih (by omega), ih (by omega), ← hsucc]
    rw [prefixWeight_succ_update r hi ω true, prefixWeight_succ_update r hi ω false]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring

private lemma prob_histAtom_eq {N : ℕ} (r : ℕ → ℕ → ℝ) {i : ℕ} (hi : i ≤ N) (ω : Path N) :
    prob r (histAtom i ω) = prefixWeight r i ω := by
  have h := prob_histAtom r (N - i) (by omega) ω
  have heq : N - (N - i) = i := by omega
  rwa [heq] at h

private lemma prefixWeight_pos {N : ℕ} {r : ℕ → ℕ → ℝ}
    (hr : ∀ i j, j ≤ i → i < N → 0 < r i j ∧ r i j < 1) (i : ℕ) (ω : Path N) :
    0 < prefixWeight r i ω := by
  unfold prefixWeight
  apply Finset.prod_pos
  intro m _
  have hrm := hr m.1 (lev m.1 ω) (lev_le m.1 ω) m.2
  split_ifs
  · exact hrm.1
  · linarith

private lemma prob_histAtom_step_true {N : ℕ} (r : ℕ → ℕ → ℝ) {i : ℕ} (hi : i < N) (ω : Path N) :
    prob r ({ω' : Path N | ω' ⟨i, hi⟩ = true} ∩ histAtom i ω) =
      r i (lev i ω) * prob r (histAtom i ω) := by
  have hset : {ω' : Path N | ω' ⟨i, hi⟩ = true} ∩ histAtom i ω =
      histAtom (i + 1) (Function.update ω ⟨i, hi⟩ true) := by
    ext ω'
    simp only [mem_inter_iff, histAtom]
    change (ω' ⟨i, hi⟩ = true ∧ ∀ m : Fin N, (m : ℕ) < i → ω' m = ω m) ↔
      ∀ m : Fin N, (m : ℕ) < i + 1 → ω' m = Function.update ω ⟨i, hi⟩ true m
    constructor
    · rintro ⟨h1, h2⟩ m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
      · rw [Function.update_of_ne (fun e => by have := congrArg Fin.val e; simp at this; omega)]
        exact h2 m hlt
      · have hm' : m = ⟨i, hi⟩ := Fin.ext heq
        subst hm'
        simpa using h1
    · intro h
      refine ⟨by simpa using h ⟨i, hi⟩ (Nat.lt_succ_self i), fun m hm => ?_⟩
      have := h m (Nat.lt_succ_of_lt hm)
      rwa [Function.update_of_ne (fun e => by have := congrArg Fin.val e; simp at this; omega)] at this
  rw [hset, prob_histAtom_eq r (by omega), prob_histAtom_eq r (by omega),
    prefixWeight_succ_update r hi ω true]
  simp

private lemma cprob_step_true {N : ℕ} {r : ℕ → ℕ → ℝ}
    (hr : ∀ i j, j ≤ i → i < N → 0 < r i j ∧ r i j < 1) {i : ℕ} (hi : i < N) (ω : Path N) :
    cprob r {ω' : Path N | ω' ⟨i, hi⟩ = true} (histAtom i ω) = r i (lev i ω) := by
  unfold cprob
  rw [prob_histAtom_step_true r hi ω]
  have hp : prob r (histAtom i ω) ≠ 0 := by
    rw [prob_histAtom_eq r (by omega)]
    exact ne_of_gt (prefixWeight_pos hr i ω)
  exact mul_div_cancel_right₀ _ hp

private lemma integral_two_step {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (c₁ c₂ : ℝ) :
    ∫ y in Ioi (0 : ℝ), (if y ≤ a then c₁ else if y ≤ b then c₂ else 0) =
      a * c₁ + (b - a) * c₂ := by
  let f : ℝ → ℝ := fun y => if y ≤ a then c₁ else if y ≤ b then c₂ else 0
  have hunion1 : Ioi (0 : ℝ) = Ioc 0 b ∪ Ioi b := by
    ext y; simp only [mem_union, mem_Ioi, mem_Ioc]; constructor
    · intro hy; by_cases h : y ≤ b
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hy, _⟩ | hy)
      · exact hy
      · linarith
  have hdisj1 : Disjoint (Ioc (0 : ℝ) b) (Ioi b) := by
    rw [Set.disjoint_left]; intro y h1 h2; linarith [h1.2, mem_Ioi.mp h2]
  have hunion2 : Ioc (0 : ℝ) b = Ioc 0 a ∪ Ioc a b := (Ioc_union_Ioc_eq_Ioc ha hab).symm
  have hdisj2 : Disjoint (Ioc (0 : ℝ) a) (Ioc a b) := by
    rw [Set.disjoint_left]; intro y h1 h2; linarith [h1.2, h2.1]
  have hf_Ioi : EqOn f (fun _ => (0 : ℝ)) (Ioi b) := by
    intro y hy
    have hgt : b < y := mem_Ioi.mp hy
    simp [f, not_le.mpr (lt_of_le_of_lt hab hgt), not_le.mpr hgt]
  have hf_Ioc1 : EqOn f (fun _ => c₁) (Ioc 0 a) := by
    intro y hy; simp [f, hy.2]
  have hf_Ioc2 : EqOn f (fun _ => c₂) (Ioc a b) := by
    intro y hy; simp [f, not_le.mpr hy.1, hy.2]
  have hint1 : IntegrableOn f (Ioc 0 a) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun hf_Ioc1.symm measurableSet_Ioc
  have hint2 : IntegrableOn f (Ioc a b) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun hf_Ioc2.symm measurableSet_Ioc
  have hint_Ioc : IntegrableOn f (Ioc 0 b) volume := by
    rw [hunion2]; exact hint1.union hint2
  have hint_Ioi : IntegrableOn f (Ioi b) volume :=
    (integrableOn_zero (μ := volume) (s := Ioi b)).congr_fun hf_Ioi.symm measurableSet_Ioi
  change ∫ y in Ioi (0 : ℝ), f y = a * c₁ + (b - a) * c₂
  rw [hunion1, setIntegral_union hdisj1 measurableSet_Ioi hint_Ioc hint_Ioi]
  rw [setIntegral_congr_fun measurableSet_Ioi hf_Ioi, integral_zero, add_zero]
  rw [hunion2, setIntegral_union hdisj2 measurableSet_Ioc hint1 hint2]
  rw [setIntegral_congr_fun measurableSet_Ioc hf_Ioc1,
    setIntegral_congr_fun measurableSet_Ioc hf_Ioc2]
  simp only [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ha,
    Real.volume_real_Ioc_of_le hab, sub_zero]

private lemma uAux_nonneg {N : ℕ} {x q : ℕ → ℕ → ℝ} {g : ℝ → ℝ}
    (hq : ∀ i j, j ≤ i → i < N → 0 < q i j ∧ q i j < 1)
    (hg : ∀ y, 0 ≤ g y) {n : ℕ} (hn : n ≤ N) :
    ∀ d, d ≤ n → ∀ j, j ≤ n - d → 0 ≤ uAux x q g n d j := by
  intro d
  induction d with
  | zero =>
    intro _ j _
    exact hg (x n j)
  | succ d ih =>
    intro hd j hj
    simp only [uAux]
    have hqstep := hq (n - (d + 1)) j hj (by omega)
    have h1 : 0 ≤ uAux x q g n d (j + 1) := ih (by omega) (j + 1) (by omega)
    have h2 : 0 ≤ uAux x q g n d j := ih (by omega) j (by omega)
    have hq1 : 0 ≤ q (n - (d + 1)) j := le_of_lt hqstep.1
    have hq2 : 0 ≤ 1 - q (n - (d + 1)) j := by linarith [hqstep.2]
    exact add_nonneg (mul_nonneg hq1 h1) (mul_nonneg hq2 h2)

private noncomputable def pwlInterp (a b : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => b 0
  | k + 1, y =>
      if y ≤ a k then pwlInterp a b k y
      else if y ≤ a (k + 1) then b k + (y - a k) / (a (k + 1) - a k) * (b (k + 1) - b k)
      else b (k + 1)

private lemma pwlInterp_props (a b : ℕ → ℝ) (s : ℕ)
    (ha : StrictMonoOn a (Iic s))
    (hb : ∀ j j', j ≤ j' → j' ≤ s → b j ≤ b j') :
    ∀ k, k ≤ s →
      Continuous (pwlInterp a b k) ∧
      Monotone (pwlInterp a b k) ∧
      (∀ y, b 0 ≤ pwlInterp a b k y ∧ pwlInterp a b k y ≤ b k) ∧
      (∀ y, a k ≤ y → pwlInterp a b k y = b k) ∧
      (∀ j, j ≤ k → pwlInterp a b k (a j) = b j) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨continuous_const, monotone_const, fun _ => ⟨le_rfl, le_rfl⟩, fun _ _ => rfl, ?_⟩
    intro j hj
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    rfl
  | succ k ih =>
    intro hk
    rcases ih (by omega) with ⟨hcont_k, hmono_k, hbdd_k, htail_k, hval_k⟩
    have hak : a k < a (k + 1) := ha (show k ≤ s by omega) hk (Nat.lt_succ_self k)
    have hdenom : 0 < a (k + 1) - a k := sub_pos.mpr hak
    have hbk : b k ≤ b (k + 1) := hb k (k + 1) (Nat.le_succ k) hk
    let lin : ℝ → ℝ := fun y => b k + (y - a k) / (a (k + 1) - a k) * (b (k + 1) - b k)
    have hlin_cont : Continuous lin := by unfold lin; fun_prop
    have hlin_ak : lin (a k) = b k := by simp [lin]
    have hlin_ak1 : lin (a (k + 1)) = b (k + 1) := by simp [lin, div_self (ne_of_gt hdenom)]
    have hlin_mono : Monotone lin := by
      intro y₁ y₂ hy
      unfold lin
      have hdiff : 0 ≤ b (k + 1) - b k := sub_nonneg.mpr hbk
      have hdiv : (y₁ - a k) / (a (k + 1) - a k) ≤ (y₂ - a k) / (a (k + 1) - a k) :=
        div_le_div_of_nonneg_right (sub_le_sub_right hy (a k)) (le_of_lt hdenom)
      linarith [mul_le_mul_of_nonneg_right hdiv hdiff]
    have hlin_ge : ∀ y, a k ≤ y → b k ≤ lin y := fun y hy => by rw [← hlin_ak]; exact hlin_mono hy
    have hlin_le : ∀ y, y ≤ a (k + 1) → lin y ≤ b (k + 1) := fun y hy => by
      rw [← hlin_ak1]; exact hlin_mono hy
    have hcont_right : Continuous (fun y => if y ≤ a (k + 1) then lin y else b (k + 1)) :=
      Continuous.if_le hlin_cont continuous_const continuous_id continuous_const
        (fun y hy => by rw [hy, hlin_ak1])
    have hcont : Continuous (pwlInterp a b (k + 1)) := by
      change Continuous (fun y => if y ≤ a k then pwlInterp a b k y
        else if y ≤ a (k + 1) then lin y else b (k + 1))
      refine Continuous.if_le hcont_k hcont_right continuous_id continuous_const ?_
      intro y hy
      rw [hy, hval_k k le_rfl, if_pos (le_of_lt hak), hlin_ak]
    have hmono : Monotone (pwlInterp a b (k + 1)) := by
      intro y₁ y₂ hy
      change (if y₁ ≤ a k then pwlInterp a b k y₁
        else if y₁ ≤ a (k + 1) then lin y₁ else b (k + 1)) ≤
        (if y₂ ≤ a k then pwlInterp a b k y₂
        else if y₂ ≤ a (k + 1) then lin y₂ else b (k + 1))
      by_cases h1 : y₁ ≤ a k
      · rw [if_pos h1]
        by_cases h2 : y₂ ≤ a k
        · rw [if_pos h2]; exact hmono_k hy
        · rw [if_neg h2]
          by_cases h2' : y₂ ≤ a (k + 1)
          · rw [if_pos h2']; exact le_trans (hbdd_k y₁).2 (hlin_ge y₂ (le_of_not_ge h2))
          · rw [if_neg h2']; exact le_trans (hbdd_k y₁).2 hbk
      · rw [if_neg h1, if_neg (fun h => h1 (le_trans hy h))]
        by_cases h1' : y₁ ≤ a (k + 1)
        · rw [if_pos h1']
          by_cases h2' : y₂ ≤ a (k + 1)
          · rw [if_pos h2']; exact hlin_mono hy
          · rw [if_neg h2']; exact hlin_le y₁ h1'
        · rw [if_neg h1', if_neg (fun h => h1' (le_trans hy h))]
    have hbdd : ∀ y, b 0 ≤ pwlInterp a b (k + 1) y ∧ pwlInterp a b (k + 1) y ≤ b (k + 1) := by
      intro y
      change b 0 ≤ (if y ≤ a k then pwlInterp a b k y
        else if y ≤ a (k + 1) then lin y else b (k + 1)) ∧
        (if y ≤ a k then pwlInterp a b k y
        else if y ≤ a (k + 1) then lin y else b (k + 1)) ≤ b (k + 1)
      have hb0k : b 0 ≤ b k := hb 0 k (Nat.zero_le k) (by omega)
      split_ifs with h1 h2
      · exact ⟨(hbdd_k y).1, le_trans (hbdd_k y).2 hbk⟩
      · exact ⟨le_trans hb0k (hlin_ge y (le_of_not_ge h1)), hlin_le y h2⟩
      · exact ⟨le_trans hb0k hbk, le_rfl⟩
    have htail : ∀ y, a (k + 1) ≤ y → pwlInterp a b (k + 1) y = b (k + 1) := by
      intro y hy
      change (if y ≤ a k then pwlInterp a b k y
        else if y ≤ a (k + 1) then lin y else b (k + 1)) = b (k + 1)
      rw [if_neg (by linarith)]
      split_ifs with h2
      · have heq : y = a (k + 1) := le_antisymm h2 hy
        rw [heq, hlin_ak1]
      · rfl
    have hval : ∀ j, j ≤ k + 1 → pwlInterp a b (k + 1) (a j) = b j := by
      intro j hj
      by_cases hjk : j ≤ k
      · have hle : a j ≤ a k := by
          rcases eq_or_lt_of_le hjk with rfl | hlt
          · exact le_rfl
          · exact le_of_lt (ha (show j ≤ s by omega) (show k ≤ s by omega) hlt)
        change (if a j ≤ a k then pwlInterp a b k (a j)
          else if a j ≤ a (k + 1) then lin (a j) else b (k + 1)) = b j
        rw [if_pos hle]
        exact hval_k j hjk
      · have hj' : j = k + 1 := by omega
        subst hj'
        exact htail (a (k + 1)) le_rfl
    exact ⟨hcont, hmono, hbdd, htail, hval⟩

private lemma condE_one_step {N : ℕ} {x p : ℕ → ℕ → ℝ} {φ : ℕ → ℝ → ℝ}
    (htree : IsBinomialTree N x p) (hφ : ∀ n, 1 ≤ n → n ≤ N → IsDistortion (φ n))
    (h314 : Cond314 N x p φ)
    {Ψ : ℕ → ℕ → ℝ → ℝ → ℝ} (hΨ : IsDynamicDistortion N Ψ) (hTC : IsTimeConsistent N x p Ψ)
    (hinit : InitialCondition N x φ Ψ)
    {i : ℕ} (hiN : i < N) {g : ℝ → ℝ} (hg : InI g) (ω : Path N) :
    condE x p Ψ i (i + 1) (fun ω' => g (X x (i + 1) ω')) ω =
      qPlus N x p φ i (lev i ω) * g (x (i + 1) (lev i ω + 1)) +
        (1 - qPlus N x p φ i (lev i ω)) * g (x (i + 1) (lev i ω)) := by
  let j := lev i ω
  have hji : j ≤ i := lev_le i ω
  let v₀ := g (x (i + 1) j)
  let v₁ := g (x (i + 1) (j + 1))
  have hv₀ : 0 ≤ v₀ := hg.2.2.1 _
  have hv01 : v₀ ≤ v₁ := by
    apply hg.2.1
    exact le_of_lt (htree.1 (i + 1) hiN (show j ≤ i + 1 by omega) (show j + 1 ≤ i + 1 by omega)
      (Nat.lt_succ_self j))
  have hdist := (hΨ i (i + 1) (Nat.lt_succ_self i) hiN).2 (X x i ω)
  have h1step : Ψ i (i + 1) (X x i ω) (p i j) = qPlus N x p φ i j := by
    simpa [X, j] using uniqueness_one_step N x p φ htree hφ h314 Ψ hΨ hTC hinit i j hji hiN
  have hhp : prob p (histAtom i ω) ≠ 0 := by
    rw [prob_histAtom_eq p (by omega)]
    exact ne_of_gt (prefixWeight_pos htree.2 i ω)
  unfold condE
  have hcongr : EqOn
      (fun y : ℝ => Ψ i (i + 1) (X x i ω)
        (cprob p {ω' | y ≤ g (X x (i + 1) ω')} (histAtom i ω)))
      (fun y : ℝ => if y ≤ v₀ then (1 : ℝ) else if y ≤ v₁ then qPlus N x p φ i j else 0) (Ioi 0) := by
    intro y hy
    dsimp only
    by_cases hy0 : y ≤ v₀
    · rw [if_pos hy0]
      have hsub : {ω' : Path N | y ≤ g (X x (i + 1) ω')} ∩ histAtom i ω = histAtom i ω := by
        ext ω'
        simp only [mem_inter_iff, and_iff_right_iff_imp]
        intro hha
        have hlev : j ≤ lev (i + 1) ω' := by
          rw [lev_succ hiN ω', lev_congr_histAtom le_rfl hha]; omega
        have hxle : x (i + 1) j ≤ X x (i + 1) ω' :=
          (htree.1 (i + 1) hiN).monotoneOn (show j ≤ i + 1 by omega) (lev_le (i + 1) ω') hlev
        exact le_trans hy0 (hg.2.1 hxle)
      simp only [cprob, hsub, div_self hhp, hdist.2.2.2]
    · rw [if_neg hy0]
      by_cases hy1 : y ≤ v₁
      · rw [if_pos hy1]
        have hset : {ω' : Path N | y ≤ g (X x (i + 1) ω')} ∩ histAtom i ω =
            {ω' : Path N | ω' ⟨i, hiN⟩ = true} ∩ histAtom i ω := by
          ext ω'
          simp only [mem_inter_iff]
          change (y ≤ g (X x (i + 1) ω') ∧ ω' ∈ histAtom i ω) ↔
            (ω' ⟨i, hiN⟩ = true ∧ ω' ∈ histAtom i ω)
          constructor
          · rintro ⟨hyg, hha⟩
            refine ⟨?_, hha⟩
            by_contra hne
            have hfalse : ω' ⟨i, hiN⟩ = false := Bool.eq_false_iff.mpr hne
            have hlev : lev (i + 1) ω' = j := by
              rw [lev_succ hiN ω', lev_congr_histAtom le_rfl hha, hfalse]; simp [j]
            have : g (X x (i + 1) ω') = v₀ := by simp [X, hlev, v₀]
            rw [this] at hyg
            exact hy0 hyg
          · rintro ⟨ht, hha⟩
            refine ⟨?_, hha⟩
            have hlev : lev (i + 1) ω' = j + 1 := by
              rw [lev_succ hiN ω', lev_congr_histAtom le_rfl hha, ht]; simp [j]
            have : g (X x (i + 1) ω') = v₁ := by simp [X, hlev, v₁]
            rwa [this]
        have hc : cprob p {ω' | y ≤ g (X x (i + 1) ω')} (histAtom i ω) = p i j := by
          unfold cprob
          rw [hset]
          exact cprob_step_true htree.2 hiN ω
        rw [hc, h1step]
      · rw [if_neg hy1]
        have hempty : {ω' : Path N | y ≤ g (X x (i + 1) ω')} ∩ histAtom i ω = ∅ := by
          ext ω'
          simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
          intro hyg hha
          have hlev : lev (i + 1) ω' ≤ j + 1 := by
            rw [lev_succ hiN ω', lev_congr_histAtom le_rfl hha]
            cases ω' ⟨i, hiN⟩ <;> simp [j]
          have hxle : X x (i + 1) ω' ≤ x (i + 1) (j + 1) :=
            (htree.1 (i + 1) hiN).monotoneOn (lev_le (i + 1) ω') (show j + 1 ≤ i + 1 by omega) hlev
          exact hy1 (le_trans hyg (hg.2.1 hxle))
        have hp0 : prob p (∅ : Set (Path N)) = 0 := by classical simp [prob]
        simp only [cprob, hempty, hp0, zero_div, hdist.2.2.1]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_two_step hv₀ hv01]
  ring

theorem solution (N : ℕ) (x p : ℕ → ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (htree : IsBinomialTree N x p) (hφ : ∀ n, 1 ≤ n → n ≤ N → IsDistortion (φ n))
    (h314 : Cond314 N x p φ)
    (Ψ : ℕ → ℕ → ℝ → ℝ → ℝ) (hΨ : IsDynamicDistortion N Ψ) (hTC : IsTimeConsistent N x p Ψ)
    (hinit : InitialCondition N x φ Ψ) :
    ∀ i n, i < n → n ≤ N → ∀ g : ℝ → ℝ, InI g → ∀ ω : Path N,
      condE x p Ψ i n (fun ω' => g (X x n ω')) ω =
        cexp (qPlus N x p φ) (fun ω' => g (X x n ω')) (histAtom i ω) := by
  let q := qPlus N x p φ
  have hq : ∀ i j, j ≤ i → i < N → 0 < q i j ∧ q i j < 1 :=
    q_mem_Ioo N x p φ htree hφ h314
  have hmain : ∀ d : ℕ, ∀ i n, n - i = d + 1 → n ≤ N → ∀ g : ℝ → ℝ, InI g → ∀ ω : Path N,
      condE x p Ψ i n (fun ω' => g (X x n ω')) ω = uLemma x q g n i (lev i ω) := by
    intro d
    induction d with
    | zero =>
      intro i n hni hnN g hg ω
      have hn : n = i + 1 := by omega
      subst hn
      rw [condE_one_step htree hφ h314 hΨ hTC hinit (by omega) hg ω]
      unfold uLemma
      have hsub : i + 1 - i = 1 := by omega
      rw [hsub]
      simp [uAux, q]
    | succ d ih =>
      intro i n hni hnN g hg ω
      have hi1_lt : i + 1 < n := by omega
      have hL33 := lemma_3_3 N x p φ htree hφ h314 g hg n (by omega) hnN
      let u_next : ℕ → ℝ := fun j => uLemma x q g n (i + 1) j
      have hu_mono : ∀ j j', j ≤ j' → j' ≤ i + 1 → u_next j ≤ u_next j' :=
        hL33.1 (i + 1) (by omega)
      have hu_nonneg : 0 ≤ u_next 0 :=
        uAux_nonneg hq hg.2.2.1 hnN (n - (i + 1)) (by omega) 0 (by omega)
      let h : ℝ → ℝ := pwlInterp (x (i + 1)) u_next (i + 1)
      have hprops := pwlInterp_props (x (i + 1)) u_next (i + 1)
        (htree.1 (i + 1) (by omega)) hu_mono (i + 1) le_rfl
      have hh_InI : InI h := by
        refine ⟨hprops.1, hprops.2.1, fun y => le_trans hu_nonneg (hprops.2.2.1 y).1, ?_⟩
        exact ⟨u_next (i + 1), by rintro _ ⟨y, rfl⟩; exact (hprops.2.2.1 y).2⟩
      have hh_val : ∀ j, j ≤ i + 1 → h (x (i + 1) j) = uLemma x q g n (i + 1) j :=
        hprops.2.2.2.2
      have hinner : condE x p Ψ (i + 1) n (fun ω' : Path N => g (X x n ω')) =
          fun ω' : Path N => h (X x (i + 1) ω') := by
        funext ω'
        rw [ih (i + 1) n (by omega) hnN g hg ω', X, hh_val (lev (i + 1) ω') (lev_le (i + 1) ω')]
      rw [hTC i (i + 1) n (Nat.lt_succ_self i) hi1_lt hnN g hg ω, hinner]
      rw [condE_one_step htree hφ h314 hΨ hTC hinit (by omega) hh_InI ω]
      have hji : lev i ω ≤ i := lev_le i ω
      rw [hh_val (lev i ω + 1) (by omega), hh_val (lev i ω) (by omega)]
      unfold uLemma
      have hsub : n - i = (n - (i + 1)) + 1 := by omega
      have hidx : n - ((n - (i + 1)) + 1) = i := by omega
      rw [hsub]
      simp only [uAux, hidx, q]
  intro i n hin hnN g hg ω
  have hL33 := lemma_3_3 N x p φ htree hφ h314 g hg n (by omega) hnN
  rw [hL33.2 i (by omega) ω]
  exact hmain (n - i - 1) i n (by omega) hnN g hg ω
