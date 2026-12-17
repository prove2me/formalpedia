-- Prove2me | solution 1 for WSSRobust.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:36:21.727899+00:00
-- url     : https://prove2.me/submissions/411cb04e-2f2f-40fe-82b4-4c12b79f960a

import Mathlib
import Definitions.hex_2e.hex_d7.Def_WSSRobust_Observables

noncomputable section

open scoped Matrix Topology
open Filter

open WSSRobust
open QAlgorithms QAlgorithms.Schur

namespace Lemma12Aux

/-- Rows of a smaller Young diagram are not longer. -/
lemma rowLen_le_of_le {μ ν : YoungDiagram} (h : μ ≤ ν) (i : ℕ) : μ.rowLen i ≤ ν.rowLen i := by
  by_contra hlt
  push_neg at hlt
  have hmem : (i, ν.rowLen i) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hlt
  have hmem' : (i, ν.rowLen i) ∈ ν := h hmem
  exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp hmem')

/-- The total excess of the rows of `ν` over those of `μ ≤ ν` is at most `|ν| - |μ|`. -/
lemma sum_rowLen_sub_le {μ ν : YoungDiagram} (h : μ ≤ ν) (S : Finset ℕ) :
    ∑ i ∈ S, (ν.rowLen i - μ.rowLen i) ≤ ν.card - μ.card := by
  classical
  have hsub : μ.cells ⊆ ν.cells := YoungDiagram.cells_subset_iff.mpr h
  set T : Finset (ℕ × ℕ) :=
    S.biUnion (fun i => ({i} : Finset ℕ) ×ˢ Finset.Ico (μ.rowLen i) (ν.rowLen i)) with hTdef
  have hT : T ⊆ ν.cells \ μ.cells := by
    intro c hc
    rw [hTdef, Finset.mem_biUnion] at hc
    obtain ⟨i, _, hc⟩ := hc
    rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico] at hc
    obtain ⟨hci, hlo, hhi⟩ := hc
    obtain ⟨c1, c2⟩ := c
    simp only at hci hlo hhi
    subst hci
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells]
    refine ⟨YoungDiagram.mem_iff_lt_rowLen.mpr hhi, fun hm => ?_⟩
    exact absurd (YoungDiagram.mem_iff_lt_rowLen.mp hm) (not_lt.mpr hlo)
  have hcardT : T.card = ∑ i ∈ S, (ν.rowLen i - μ.rowLen i) := by
    rw [hTdef, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro i _
      rw [Finset.card_product, Finset.card_singleton, Nat.card_Ico, one_mul]
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro c hc1 hc2
      rw [Finset.mem_product, Finset.mem_singleton] at hc1 hc2
      exact hij (hc1.1.symm.trans hc2.1)
  have hle := Finset.card_le_card hT
  rw [Finset.card_sdiff_of_subset hsub] at hle
  unfold YoungDiagram.card
  omega

/-- For a partition `λ ⊢ n` containing a partition `μ ⊢ n - 1`, each row grows by at most one. -/
lemma rowLen_le_succ {d n : ℕ} (lam : Partition d n) (mu : Partition d (n - 1))
    (h : mu.val ≤ lam.val) (hn : 1 ≤ n) (i : ℕ) :
    lam.val.rowLen i ≤ mu.val.rowLen i + 1 := by
  have hs := sum_rowLen_sub_le h {i}
  rw [Finset.sum_singleton, lam.2.1, mu.2.1] at hs
  omega

/-- For a partition `λ ⊢ n` containing a partition `μ ⊢ n - 1`, the total growth of the first
`d` rows is at most one. -/
lemma sum_fin_rowLen_sub_le {d n : ℕ} (lam : Partition d n) (mu : Partition d (n - 1))
    (h : mu.val ≤ lam.val) (hn : 1 ≤ n) :
    ∑ i : Fin d, (lam.val.rowLen i - mu.val.rowLen i) ≤ 1 := by
  have hs := sum_rowLen_sub_le h (Finset.range d)
  rw [lam.2.1, mu.2.1] at hs
  rw [Fin.sum_univ_eq_sum_range (fun i => lam.val.rowLen i - mu.val.rowLen i) d]
  omega

/-- The one-box bound for `λ_k / n`, pairwise. -/
lemma pair_est_bound {d n : ℕ} (lam lam' : Partition d n) (mu : Partition d (n - 1))
    (h1 : mu.val ≤ lam.val) (h2 : mu.val ≤ lam'.val) (k : Fin d) :
    |estimate lam k - estimate lam' k| ≤ 1 / (n : ℝ) := by
  simp only [WSSRobust.estimate, KWSpectrum.Estimator.youngFrac]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  · have a1 := rowLen_le_of_le h1 k
    have a2 := rowLen_le_of_le h2 k
    have b1 := rowLen_le_succ lam mu h1 hn k
    have b2 := rowLen_le_succ lam' mu h2 hn k
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← sub_div, abs_div, abs_of_pos hnpos]
    apply div_le_div_of_nonneg_right _ hnpos.le
    have c1 : (lam'.val.rowLen k : ℝ) ≤ lam.val.rowLen k + 1 := by
      exact_mod_cast (by omega : lam'.val.rowLen k ≤ lam.val.rowLen k + 1)
    have c2 : (lam.val.rowLen k : ℝ) ≤ lam'.val.rowLen k + 1 := by
      exact_mod_cast (by omega : lam.val.rowLen k ≤ lam'.val.rowLen k + 1)
    rw [abs_le]
    constructor <;> linarith

/-- The one-box bound for the loss `½‖λ/n - q‖₁`, pairwise. -/
lemma pair_loss_bound {d n : ℕ} (lam lam' : Partition d n) (mu : Partition d (n - 1))
    (h1 : mu.val ≤ lam.val) (h2 : mu.val ≤ lam'.val) (q : Fin d → ℝ) :
    |loss q lam - loss q lam'| ≤ 1 / (n : ℝ) := by
  simp only [WSSRobust.loss, WSSRobust.tvDist]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp [WSSRobust.estimate, KWSpectrum.Estimator.youngFrac]
  · have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    -- termwise: |λ_i - λ'_i| ≤ (λ_i - μ_i) + (λ'_i - μ_i)
    have key : ∀ i : Fin d, |estimate lam i - estimate lam' i| ≤
        (((lam.val.rowLen i - mu.val.rowLen i : ℕ) : ℝ) +
          ((lam'.val.rowLen i - mu.val.rowLen i : ℕ) : ℝ)) / n := by
      intro i
      have a1 := rowLen_le_of_le h1 i
      have a2 := rowLen_le_of_le h2 i
      simp only [WSSRobust.estimate, KWSpectrum.Estimator.youngFrac]
      rw [← sub_div, abs_div, abs_of_pos hnpos]
      apply div_le_div_of_nonneg_right _ hnpos.le
      rw [Nat.cast_sub a1, Nat.cast_sub a2, abs_le]
      constructor <;> linarith [(Nat.cast_le (α := ℝ)).mpr a1, (Nat.cast_le (α := ℝ)).mpr a2]
    have s1 := sum_fin_rowLen_sub_le lam mu h1 hn
    have s2 := sum_fin_rowLen_sub_le lam' mu h2 hn
    have s1' : (∑ i : Fin d, ((lam.val.rowLen i - mu.val.rowLen i : ℕ) : ℝ)) ≤ 1 := by
      exact_mod_cast s1
    have s2' : (∑ i : Fin d, ((lam'.val.rowLen i - mu.val.rowLen i : ℕ) : ℝ)) ≤ 1 := by
      exact_mod_cast s2
    calc |(∑ i, |estimate lam i - q i|) / 2 - (∑ i, |estimate lam' i - q i|) / 2|
        = |∑ i, (|estimate lam i - q i| - |estimate lam' i - q i|)| / 2 := by
          rw [← sub_div, abs_div, Finset.sum_sub_distrib]
          norm_num
      _ ≤ (∑ i, |estimate lam i - estimate lam' i|) / 2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          have := abs_abs_sub_abs_le_abs_sub (estimate lam i - q i) (estimate lam' i - q i)
          simpa using this
      _ ≤ (∑ i : Fin d, (((lam.val.rowLen i - mu.val.rowLen i : ℕ) : ℝ) +
            ((lam'.val.rowLen i - mu.val.rowLen i : ℕ) : ℝ)) / n) / 2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact Finset.sum_le_sum fun i _ => key i
      _ = ((∑ i : Fin d, ((lam.val.rowLen i - mu.val.rowLen i : ℕ) : ℝ)) +
            (∑ i : Fin d, ((lam'.val.rowLen i - mu.val.rowLen i : ℕ) : ℝ))) / n / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ (1 + 1) / n / 2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          apply div_le_div_of_nonneg_right _ hnpos.le
          linarith
      _ = 1 / n := by ring

/-! ### Hook-shaped Young diagrams (used for the equality case) -/

/-- Cells of the hook with first row of length `a` and `b` further rows of length one. -/
def hookCells (a b : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range a).image (fun j => (0, j)) ∪ (Finset.Icc 1 b).image (fun i => (i, 0))

lemma mem_hookCells (a b : ℕ) (i j : ℕ) :
    (i, j) ∈ hookCells a b ↔ (i = 0 ∧ j < a) ∨ (1 ≤ i ∧ i ≤ b ∧ j = 0) := by
  simp only [hookCells, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Icc,
    Prod.mk.injEq]
  constructor
  · rintro (⟨j', hj', rfl, rfl⟩ | ⟨i', ⟨hi1, hi2⟩, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, hj'⟩
    · exact Or.inr ⟨hi1, hi2, rfl⟩
  · rintro (⟨rfl, hj⟩ | ⟨hi1, hi2, rfl⟩)
    · exact Or.inl ⟨j, hj, rfl, rfl⟩
    · exact Or.inr ⟨i, ⟨hi1, hi2⟩, rfl, rfl⟩

/-- The hook Young diagram `(a, 1^b)` (requires `a ≥ 1`). -/
def hook (a b : ℕ) (ha : 1 ≤ a) : YoungDiagram where
  cells := hookCells a b
  isLowerSet := by
    rintro ⟨i2, j2⟩ ⟨i1, j1⟩ ⟨hi, hj⟩ hc
    simp only [Finset.mem_coe] at hc ⊢
    rw [mem_hookCells] at hc ⊢
    simp only at hi hj
    rcases hc with ⟨rfl, hj2⟩ | ⟨hi1, hi2, rfl⟩
    · left; exact ⟨by omega, by omega⟩
    · rcases Nat.eq_zero_or_pos i1 with h0 | hpos
      · left; exact ⟨h0, by omega⟩
      · right; exact ⟨hpos, by omega, by omega⟩

lemma mem_hook {a b : ℕ} {ha : 1 ≤ a} (i j : ℕ) :
    (i, j) ∈ hook a b ha ↔ (i = 0 ∧ j < a) ∨ (1 ≤ i ∧ i ≤ b ∧ j = 0) := by
  rw [← YoungDiagram.mem_cells]
  exact mem_hookCells a b i j

lemma rowLen_eq_of {μ : YoungDiagram} {i m : ℕ} (h : ∀ j, (i, j) ∈ μ ↔ j < m) :
    μ.rowLen i = m :=
  eq_of_forall_lt_iff fun j => by rw [← YoungDiagram.mem_iff_lt_rowLen, h]

lemma colLen_eq_of {μ : YoungDiagram} {j m : ℕ} (h : ∀ i, (i, j) ∈ μ ↔ i < m) :
    μ.colLen j = m :=
  eq_of_forall_lt_iff fun i => by rw [← YoungDiagram.mem_iff_lt_colLen, h]

lemma hook_rowLen_zero {a b : ℕ} {ha : 1 ≤ a} : (hook a b ha).rowLen 0 = a :=
  rowLen_eq_of fun j => by rw [mem_hook]; omega

lemma hook_rowLen_pos {a b : ℕ} {ha : 1 ≤ a} {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ b) :
    (hook a b ha).rowLen i = 1 :=
  rowLen_eq_of fun j => by rw [mem_hook]; omega

lemma hook_rowLen_big {a b : ℕ} {ha : 1 ≤ a} {i : ℕ} (hi : b < i) :
    (hook a b ha).rowLen i = 0 :=
  rowLen_eq_of fun j => by rw [mem_hook]; omega

lemma hook_colLen_zero {a b : ℕ} {ha : 1 ≤ a} : (hook a b ha).colLen 0 = b + 1 :=
  colLen_eq_of fun i => by rw [mem_hook]; omega

lemma hook_card {a b : ℕ} {ha : 1 ≤ a} : (hook a b ha).card = a + b := by
  show (hookCells a b).card = a + b
  rw [hookCells, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun x y hxy => by simpa using hxy),
      Finset.card_image_of_injective _ (fun x y hxy => by simpa using hxy),
      Finset.card_range, Nat.card_Icc]
    omega
  · rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc] at hc1 hc2
    obtain ⟨j, _, rfl⟩ := hc1
    obtain ⟨i, ⟨hi1, _⟩, hi⟩ := hc2
    simp only [Prod.mk.injEq] at hi
    omega

lemma hook_le {a b a' b' : ℕ} (ha : 1 ≤ a) (ha' : 1 ≤ a') (h1 : a ≤ a') (h2 : b ≤ b') :
    hook a b ha ≤ hook a' b' ha' := by
  intro c hc
  obtain ⟨i, j⟩ := c
  rw [mem_hook] at hc ⊢
  omega

/-- A partition from a hook. -/
def hookP (d n a b : ℕ) (ha : 1 ≤ a) (hn : a + b = n) (hd : b + 1 ≤ d) : Partition d n :=
  ⟨hook a b ha, by rw [hook_card, hn], by rw [hook_colLen_zero]; exact hd⟩

end Lemma12Aux

open Lemma12Aux in
/-- Lemma 12 (One-box variation of the two functions we use), arXiv:2610.03582v3, p. 11
(corrected: equality in (i) needs `n ≥ 2` and `d ≥ 2`).
(i) For `f(λ) = λ_k/n`, `∆(f) ≤ 1/n`; with equality whenever `n ≥ k`, `n ≥ 2` and `d ≥ 2`
(Lean's row `k : Fin d` is the paper's row `k + 1`, so `n ≥ k` reads `k + 1 ≤ n`).
(ii) For `f(λ) = ½‖λ/n − q‖₁` with any fixed `q ∈ ℝ^d`, `∆(f) ≤ 1/n`. -/
theorem solution {d n : ℕ} :
    (∀ k : Fin d, oneBoxVariation (fun lam : Partition d n => estimate lam k) ≤ 1 / (n : ℝ)) ∧
    (∀ k : Fin d, k.val + 1 ≤ n → 2 ≤ n → 2 ≤ d →
      oneBoxVariation (fun lam : Partition d n => estimate lam k) = 1 / (n : ℝ)) ∧
    (∀ q : Fin d → ℝ, oneBoxVariation (fun lam : Partition d n => loss q lam) ≤ 1 / (n : ℝ)) := by
  have hn0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have part1 : ∀ k : Fin d,
      oneBoxVariation (fun lam : Partition d n => estimate lam k) ≤ 1 / (n : ℝ) := by
    intro k
    unfold oneBoxVariation
    refine Real.iSup_le (fun p => ?_) hn0
    obtain ⟨⟨lam, lam'⟩, mu, h1, h2⟩ := p
    exact pair_est_bound lam lam' mu h1 h2 k
  refine ⟨part1, ?_, ?_⟩
  · intro k hk hn2 hd2
    apply le_antisymm (part1 k)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hbdd : BddAbove (Set.range fun p : {p : Partition d n × Partition d n //
        ∃ μ : Partition d (n - 1), μ.val ≤ p.1.val ∧ μ.val ≤ p.2.val} =>
          |estimate p.1.1 k - estimate p.1.2 k|) := by
      refine ⟨1 / (n : ℝ), ?_⟩
      rintro _ ⟨⟨⟨lam, lam'⟩, mu, h1, h2⟩, rfl⟩
      exact pair_est_bound lam lam' mu h1 h2 k
    have hk' : k.val < d := k.2
    rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
    · -- k = 0: λ = (n), λ' = (n-1, 1), μ = (n-1)
      let lam : Partition d n := hookP d n n 0 (by omega) (by omega) (by omega)
      let lam' : Partition d n := hookP d n (n - 1) 1 (by omega) (by omega) (by omega)
      let mu : Partition d (n - 1) := hookP d (n - 1) (n - 1) 0 (by omega) (by omega) (by omega)
      have h1 : mu.val ≤ lam.val := hook_le (by omega) (by omega) (by omega) (by omega)
      have h2 : mu.val ≤ lam'.val := hook_le (by omega) (by omega) (by omega) (by omega)
      refine le_trans ?_ (le_ciSup hbdd ⟨(lam, lam'), mu, h1, h2⟩)
      have e1 : lam.val.rowLen (k : ℕ) = n := by rw [hk0]; exact hook_rowLen_zero (ha := by omega)
      have e2 : lam'.val.rowLen (k : ℕ) = n - 1 := by rw [hk0]; exact hook_rowLen_zero (ha := by omega)
      simp only [WSSRobust.estimate, KWSpectrum.Estimator.youngFrac]
      rw [e1, e2, Nat.cast_sub (by omega : 1 ≤ n)]
      rw [show (n : ℝ) / n - ((n : ℝ) - (1 : ℕ)) / n = 1 / n by field_simp; ring]
      rw [abs_of_nonneg hn0]
    · -- k ≥ 1: λ = (n-k, 1^k), λ' = (n-k+1, 1^(k-1)), μ = (n-k, 1^(k-1))
      let lam : Partition d n := hookP d n (n - k.val) k.val (by omega) (by omega) (by omega)
      let lam' : Partition d n :=
        hookP d n (n - k.val + 1) (k.val - 1) (by omega) (by omega) (by omega)
      let mu : Partition d (n - 1) :=
        hookP d (n - 1) (n - k.val) (k.val - 1) (by omega) (by omega) (by omega)
      have h1 : mu.val ≤ lam.val := hook_le (by omega) (by omega) (by omega) (by omega)
      have h2 : mu.val ≤ lam'.val := hook_le (by omega) (by omega) (by omega) (by omega)
      refine le_trans ?_ (le_ciSup hbdd ⟨(lam, lam'), mu, h1, h2⟩)
      have e1 : lam.val.rowLen (k : ℕ) = 1 := hook_rowLen_pos (ha := by omega) (by omega) le_rfl
      have e2 : lam'.val.rowLen (k : ℕ) = 0 := hook_rowLen_big (ha := by omega) (by omega)
      simp only [WSSRobust.estimate, KWSpectrum.Estimator.youngFrac]
      rw [e1, e2]
      simp only [Nat.cast_one, Nat.cast_zero, zero_div, sub_zero]
      rw [abs_of_nonneg hn0]
  · intro q
    unfold oneBoxVariation
    refine Real.iSup_le (fun p => ?_) hn0
    obtain ⟨⟨lam, lam'⟩, mu, h1, h2⟩ := p
    exact pair_loss_bound lam lam' mu h1 h2 q
