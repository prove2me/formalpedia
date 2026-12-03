-- Prove2me | solution 1 for EmulationObservedChains.adaptive_history_event_bound
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:16:59.858785+00:00
-- url     : https://prove2.me/submissions/1cd4e8ec-f94c-4c54-a5c4-be3385842ffe

import Theorems.hex_63.hex_d3.Thm_EmulationObservedChains_label_coupling_iff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped BigOperators

namespace P2MAdaptive

def value {n k : Nat} {Action : Type*}
    (label : Fin n → Fin k) (P : Action → Fin n → Fin n → ℝ)
    (policy : List (Fin k) → Action) (event : List (Fin k) → Bool) :
    Nat → List (Fin k) → Fin n → ℝ :=
  Nat.rec (motive := fun _ => List (Fin k) → Fin n → ℝ)
    (fun hist _ => if event hist then 1 else 0)
    (fun _ next hist i => ∑ j, P (policy hist) i j * next (label j :: hist) j)

lemma value_bounds {n k : Nat} {Action : Type*}
    (label : Fin n → Fin k) (P : Action → Fin n → Fin n → ℝ)
    (hpos : ∀ a i j, 0 ≤ P a i j) (hrow : ∀ a i, (∑ j, P a i j) = 1)
    (policy : List (Fin k) → Action) (event : List (Fin k) → Bool)
    (h : Nat) (hist : List (Fin k)) (i : Fin n) :
    0 ≤ value label P policy event h hist i ∧ value label P policy event h hist i ≤ 1 := by
  induction h generalizing hist i with
  | zero =>
    simp only [value, Nat.rec_zero]
    split <;> constructor <;> norm_num
  | succ h ih =>
    change 0 ≤ ∑ j, P (policy hist) i j * value label P policy event h (label j :: hist) j ∧
      (∑ j, P (policy hist) i j * value label P policy event h (label j :: hist) j) ≤ 1
    constructor
    · exact Finset.sum_nonneg (fun j _ => mul_nonneg (hpos _ _ _) (ih _ _).1)
    · calc
        _ ≤ ∑ j, P (policy hist) i j * 1 :=
          Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (ih _ _).2 (hpos _ _ _))
        _ = 1 := by simpa using hrow (policy hist) i

lemma coupled_difference {n : Nat} (p q : Fin n → ℝ) (w : Fin n → Fin n → ℝ)
    (hwr : ∀ i, (∑ j, w i j) = p i) (hwc : ∀ j, (∑ i, w i j) = q j)
    (f g : Fin n → ℝ) :
    (∑ i, p i * f i) - (∑ j, q j * g j) =
      ∑ i, ∑ j, w i j * (f i - g j) := by
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul, hwr]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, hwc]

end P2MAdaptive

theorem solution (n k : Nat) {Action : Type*}
    (label : Fin n → Fin k) (P : Action → Fin n → Fin n → ℝ)
    (hpos : ∀ a i j, 0 ≤ P a i j) (hrow : ∀ a i, (∑ j, P a i j) = 1)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hblock : ∀ a x y, label x = label y →
      (∑ c : Fin k, |(∑ j, if label j = c then P a x j else 0) -
                       (∑ j, if label j = c then P a y j else 0)|) ≤ 2 * ε)
    (policy : List (Fin k) → Action) (event : List (Fin k) → Bool)
    (h : Nat) (x y : Fin n) (hxy : label x = label y) :
    let value : Nat → List (Fin k) → Fin n → ℝ :=
      Nat.rec (motive := fun _ => List (Fin k) → Fin n → ℝ)
        (fun hist _ => if event hist then 1 else 0)
        (fun _ next hist i => ∑ j, P (policy hist) i j * next (label j :: hist) j)
    |value h [label x] x - value h [label y] y| ≤ 1 - (1 - ε)^h := by
  classical
  change |P2MAdaptive.value label P policy event h [label x] x -
    P2MAdaptive.value label P policy event h [label y] y| ≤ 1 - (1 - ε) ^ h
  have main : ∀ t hist i j, label i = label j →
      |P2MAdaptive.value label P policy event t hist i -
        P2MAdaptive.value label P policy event t hist j| ≤ 1 - (1 - ε) ^ t := by
    intro t
    induction t with
    | zero =>
      intro hist i j hij
      simp [P2MAdaptive.value]
    | succ t ih =>
      intro hist i j hij
      obtain ⟨w, hw0, hwr, hwc, hbad⟩ :=
        (EmulationObservedChains.label_coupling_iff n k label
          (P (policy hist) i) (P (policy hist) j)
          (hpos (policy hist) i) (hpos (policy hist) j)
          (hrow (policy hist) i) (hrow (policy hist) j) ε hε0 hε1).mpr
          (hblock (policy hist) i j hij)
      let f := fun z => P2MAdaptive.value label P policy event t (label z :: hist) z
      have hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1 :=
        fun z => P2MAdaptive.value_bounds label P hpos hrow policy event t _ z
      have hpow0 : 0 ≤ (1 - ε) ^ t := pow_nonneg (by linarith) _
      have hpow1 : (1 - ε) ^ t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have habs : ∀ a b, |f a - f b| ≤
          (1 - (1 - ε) ^ t) + (1 - ε) ^ t * (if label a = label b then 0 else 1) := by
        intro a b
        by_cases hab : label a = label b
        · simp only [hab, if_true, mul_zero, add_zero]
          dsimp [f]
          rw [← hab]
          exact ih _ a b hab
        · simp only [hab, if_false, mul_one]
          have hdiff : |f a - f b| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [(hf a).2, (hf b).1], by linarith [(hf b).2, (hf a).1]⟩
          linarith
      have hsumw : (∑ a, ∑ b, w a b) = 1 := by
        simp_rw [hwr]
        exact hrow _ _
      change |(∑ a, P (policy hist) i a * f a) - (∑ b, P (policy hist) j b * f b)| ≤ _
      rw [P2MAdaptive.coupled_difference _ _ w hwr hwc]
      calc
        |∑ a, ∑ b, w a b * (f a - f b)|
            ≤ ∑ a, |∑ b, w a b * (f a - f b)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a, ∑ b, |w a b * (f a - f b)| :=
          Finset.sum_le_sum (fun a _ => Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ a, ∑ b, w a b * |f a - f b| := by
          simp_rw [abs_mul, abs_of_nonneg (hw0 _ _)]
        _ ≤ ∑ a, ∑ b, w a b * ((1 - (1 - ε) ^ t) +
            (1 - ε) ^ t * (if label a = label b then 0 else 1)) :=
          Finset.sum_le_sum (fun a _ => Finset.sum_le_sum
            (fun b _ => mul_le_mul_of_nonneg_left (habs a b) (hw0 a b)))
        _ = (1 - (1 - ε) ^ t) + (1 - ε) ^ t *
            (∑ a, ∑ b, if label a = label b then 0 else w a b) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          have hfirst : (∑ a, ∑ b, w a b * (1 - (1 - ε) ^ t)) = 1 - (1 - ε) ^ t := by
            simp_rw [← Finset.sum_mul]
            rw [hsumw, one_mul]
          rw [hfirst]
          congr 1
          simp_rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          split_ifs <;> ring
        _ ≤ (1 - (1 - ε) ^ t) + (1 - ε) ^ t * ε := by
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hbad hpow0)
        _ = 1 - (1 - ε) ^ (t + 1) := by rw [pow_succ]; ring
  rw [← hxy]
  exact main h [label x] x y hxy
