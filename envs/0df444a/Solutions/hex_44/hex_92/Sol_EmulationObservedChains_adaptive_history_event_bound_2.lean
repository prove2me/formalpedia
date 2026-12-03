-- Prove2me | solution 2 for EmulationObservedChains.adaptive_history_event_bound
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:18:26.859513+00:00
-- url     : https://prove2.me/submissions/b0e8ff7c-badf-4c3f-b0e6-0f020a8e95b5

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Choose
import Mathlib.Tactic.SimpRw

open scoped BigOperators

set_option autoImplicit false

theorem solution (n k : Nat) {Action : Type*}
    (label : Fin n → Fin k) (P : Action → Fin n → Fin n → ℝ)
    (hpos : ∀ a i j, 0 ≤ P a i j) (hrow : ∀ a i, (∑ j, P a i j) = 1)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hblock : ∀ a x y, label x = label y →
      (∑ c : Fin k, |(∑ j, if label j = c then P a x j else 0) -
        (∑ j, if label j = c then P a y j else 0)|) ≤ 2 * ε)
    (policy : List (Fin k) → Action) (event : List (Fin k) → Bool)
(h : Nat) (x y : Fin n) (hxy : label x = label y) :
    (fun value : Nat → List (Fin k) → Fin n → ℝ =>
       |value h [label x] x - value h [label y] y| ≤ 1 - (1 - ε) ^ h)
      (@Nat.rec (fun _ => List (Fin k) → Fin n → ℝ)
        (fun hist _ => if event hist then 1 else 0)
        (fun _ next hist i => ∑ j, P (policy hist) i j * next (label j :: hist) j)) := by
  classical
  have advance : ∀ (p q f : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpsum : (∑ i, p i) = 1) (hqsum : (∑ i, q i) = 1)
    (δ : ℝ) (hd0 : 0 ≤ δ) (hd1 : δ ≤ 1)
    (htv : (∑ c : Fin k, |(∑ j, if label j = c then p j else 0) -
      (∑ j, if label j = c then q j else 0)|) ≤ 2 * ε)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hosc : ∀ i j, label i = label j → |f i - f j| ≤ δ),
    |(∑ i, p i * f i) - (∑ i, q i * f i)| ≤ δ + (1 - δ) * ε := by
    intro p q f hp hq hpsum hqsum δ hd0 hd1 htv hf hosc
    classical
    have hex : ∀ c : Fin k, ∃ b : ℝ,
        (0 ≤ b ∧ b ≤ 1 - δ) ∧
        ∀ i : Fin n, label i = c → b ≤ f i ∧ f i ≤ b + δ := by
      intro c
      by_cases hc : ∃ i : Fin n, label i = c
      · let s : Finset (Fin n) := Finset.univ.filter (fun i => label i = c)
        have hs : s.Nonempty := by
          obtain ⟨i, hi⟩ := hc
          exact ⟨i, by simp [s, hi]⟩
        obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image s f hs
        have hjc : label j = c := (Finset.mem_filter.mp hj).2
        refine ⟨min (f j) (1 - δ), ⟨?_, min_le_right _ _⟩, ?_⟩
        · exact le_min (hf j).1 (sub_nonneg.mpr hd1)
        · intro i hi
          have hij : f j ≤ f i := hmin i (by simp [s, hi])
          constructor
          · exact le_trans (min_le_left _ _) hij
          · have hdiff : f i - f j ≤ δ :=
              (abs_le.mp (hosc i j (hi.trans hjc.symm))).2
            by_cases hm : f j ≤ 1 - δ
            · rw [min_eq_left hm]
              linarith
            · rw [min_eq_right (le_of_not_ge hm)]
              linarith [(hf i).2]
      · refine ⟨0, ⟨le_rfl, sub_nonneg.mpr hd1⟩, ?_⟩
        intro i hi
        exact False.elim (hc ⟨i, hi⟩)
    choose b hb using hex
    have hres (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
        (hw1 : ∑ i, w i = 1) :
        0 ≤ (∑ i, w i * (f i - b (label i))) ∧
        (∑ i, w i * (f i - b (label i))) ≤ δ := by
      constructor
      · apply Finset.sum_nonneg
        intro i hi
        exact mul_nonneg (hw i) (sub_nonneg.mpr ((hb (label i)).2 i rfl).1)
      · calc
          (∑ i, w i * (f i - b (label i))) ≤ ∑ i, w i * δ := by
            apply Finset.sum_le_sum
            intro i hi
            apply mul_le_mul_of_nonneg_left _ (hw i)
            linarith [((hb (label i)).2 i rfl).2]
          _ = δ := by rw [← Finset.sum_mul, hw1, one_mul]
    have hrp := hres p hp hpsum
    have hrq := hres q hq hqsum
    let d : Fin k → ℝ := fun c =>
      (∑ j, if label j = c then p j else 0) -
      (∑ j, if label j = c then q j else 0)
    have hdsum : (∑ c, d c) = 0 := by
      dsimp [d]
      rw [Finset.sum_sub_distrib]
      have hps : (∑ c : Fin k, ∑ j : Fin n, if label j = c then p j else 0) = 1 := by
        rw [Finset.sum_comm]
        simpa using hpsum
      have hqs : (∑ c : Fin k, ∑ j : Fin n, if label j = c then q j else 0) = 1 := by
        rw [Finset.sum_comm]
        simpa using hqsum
      rw [hps, hqs, sub_self]
    have hgroup (w : Fin n → ℝ) :
        (∑ i, w i * b (label i)) =
        ∑ c : Fin k, (∑ i : Fin n, if label i = c then w i else 0) * b c := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [ite_mul, zero_mul]
      simp
    have hcent : (∑ c, d c * (b c - (1 - δ) / 2)) = ∑ c, d c * b c := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hdsum, zero_mul, sub_zero]
    have hbase : (∑ i, p i * b (label i)) - (∑ i, q i * b (label i)) =
        ∑ c, d c * (b c - (1 - δ) / 2) := by
      rw [hcent, hgroup p, hgroup q, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro c hc
      dsimp [d]
      ring
    have hcabs : ∀ c, |b c - (1 - δ) / 2| ≤ (1 - δ) / 2 := by
      intro c
      apply abs_le.mpr
      constructor <;> linarith [(hb c).1.1, (hb c).1.2]
    have hbasebound : |(∑ i, p i * b (label i)) - (∑ i, q i * b (label i))| ≤
        (1 - δ) * ε := by
      rw [hbase]
      calc
        |∑ c, d c * (b c - (1 - δ) / 2)| ≤
            ∑ c, |d c * (b c - (1 - δ) / 2)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ c, |d c| * ((1 - δ) / 2) := by
          apply Finset.sum_le_sum
          intro c hc
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hcabs c) (abs_nonneg _)
        _ = (∑ c, |d c|) * ((1 - δ) / 2) := (Finset.sum_mul _ _ _).symm
        _ ≤ (2 * ε) * ((1 - δ) / 2) := by
          apply mul_le_mul_of_nonneg_right htv
          linarith
        _ = (1 - δ) * ε := by ring
    have hdecomp : (∑ i, p i * f i) - (∑ i, q i * f i) =
        ((∑ i, p i * b (label i)) - (∑ i, q i * b (label i))) +
        ((∑ i, p i * (f i - b (label i))) -
          (∑ i, q i * (f i - b (label i)))) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      ring
    have hbl := (abs_le.mp hbasebound).1
    have hbu := (abs_le.mp hbasebound).2
    apply abs_le.mpr
    constructor <;> linarith [hrp.1, hrp.2, hrq.1, hrq.2]
  let value : Nat → List (Fin k) → Fin n → ℝ :=
    Nat.rec (motive := fun _ => List (Fin k) → Fin n → ℝ)
      (fun hist _ => if event hist then 1 else 0)
      (fun _ next hist i => ∑ j, P (policy hist) i j * next (label j :: hist) j)
  change |value h [label x] x - value h [label y] y| ≤ 1 - (1 - ε) ^ h
  have hv : ∀ m hist i, 0 ≤ value m hist i ∧ value m hist i ≤ 1 := by
    intro m
    induction m with
    | zero =>
      intro hist i
      change 0 ≤ (if event hist then (1 : ℝ) else 0) ∧
        (if event hist then (1 : ℝ) else 0) ≤ 1
      split <;> norm_num
    | succ m ih =>
      intro hist i
      change 0 ≤ ∑ j, P (policy hist) i j * value m (label j :: hist) j ∧
        (∑ j, P (policy hist) i j * value m (label j :: hist) j) ≤ 1
      constructor
      · exact Finset.sum_nonneg (fun j hj =>
          mul_nonneg (hpos (policy hist) i j) (ih (label j :: hist) j).1)
      · calc
          (∑ j, P (policy hist) i j * value m (label j :: hist) j) ≤
              ∑ j, P (policy hist) i j * 1 :=
            Finset.sum_le_sum (fun j hj =>
              mul_le_mul_of_nonneg_left (ih (label j :: hist) j).2 (hpos (policy hist) i j))
          _ = 1 := by simpa using hrow (policy hist) i
  have hb : ∀ m : Nat, 0 ≤ 1 - (1 - ε) ^ m ∧ 1 - (1 - ε) ^ m ≤ 1 := by
    intro m
    have hn : 0 ≤ (1 - ε) ^ m := pow_nonneg (by linarith) m
    have hl : (1 - ε) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    constructor <;> linarith
  have hc : ∀ m hist i j, label i = label j →
      |value m hist i - value m hist j| ≤ 1 - (1 - ε) ^ m := by
    intro m
    induction m with
    | zero =>
      intro hist i j hij
      simp [value]
    | succ m ih =>
      intro hist i j hij
      have hf : ∀ u, 0 ≤ value m (label u :: hist) u ∧
          value m (label u :: hist) u ≤ 1 := fun u => hv m (label u :: hist) u
      have ho : ∀ u v, label u = label v →
          |value m (label u :: hist) u - value m (label v :: hist) v| ≤ 1 - (1 - ε) ^ m := by
        intro u v huv
        rw [huv]
        exact ih (label v :: hist) u v huv
      have hs := advance (P (policy hist) i) (P (policy hist) j)
        (fun u => value m (label u :: hist) u)
        (hpos (policy hist) i) (hpos (policy hist) j)
        (hrow (policy hist) i) (hrow (policy hist) j)
        (1 - (1 - ε) ^ m) (hb m).1 (hb m).2
        (hblock (policy hist) i j hij) hf ho
      change |(∑ u, P (policy hist) i u * value m (label u :: hist) u) -
        (∑ u, P (policy hist) j u * value m (label u :: hist) u)| ≤ 1 - (1 - ε) ^ (m + 1)
      calc
        _ ≤ (1 - (1 - ε) ^ m) + (1 - (1 - (1 - ε) ^ m)) * ε := hs
        _ = 1 - (1 - ε) ^ (m + 1) := by rw [pow_succ]; ring
  simpa only [hxy] using hc h [label x] x y hxy
