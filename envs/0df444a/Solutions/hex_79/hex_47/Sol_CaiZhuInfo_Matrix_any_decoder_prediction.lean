-- Prove2me | solution 1 for CaiZhuInfo.Matrix.any_decoder_prediction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:53:52.010034+00:00
-- url     : https://prove2.me/submissions/55fd5bfa-e380-436d-8291-bf3f390c4873

import Mathlib
import Definitions.hex_63.hex_b4.Def_CaiZhuInfo_Matrix_matrixProduct
import Theorems.hex_d6.hex_34.Thm_CaiZhuInfo_Matrix_optimal_prediction_bound

open MeasureTheory
open scoped Classical ENNReal

namespace CZ_PRED
open CaiZhuInfo.Matrix

theorem mass_nonneg {A : Type} (p : PMF A) (a : A) : 0 ≤ mass p a := ENNReal.toReal_nonneg

theorem sum_mass {A : Type} [Fintype A] (p : PMF A) : ∑ a, mass p a = 1 := by
  unfold mass
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a)]
  have h := PMF.tsum_coe p
  rw [tsum_fintype] at h
  rw [h, ENNReal.toReal_one]

theorem mass_map {A B : Type} [Fintype A] (p : PMF A) (g : A → B) (b : B) :
    mass (p.map g) b = ∑ a, if g a = b then mass p a else 0 := by
  unfold mass
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ => by split_ifs <;> simp [p.apply_ne_top])]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : g a = b
  · simp [h]
  · rw [if_neg (Ne.symm h), if_neg h]; simp

theorem mass_uniform {A : Type} [Fintype A] [Nonempty A] (a : A) :
    mass (uniformLaw A) a = 1 / (Fintype.card A : ℝ) := by
  unfold mass uniformLaw
  rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- Gibbs core: `Σ p (log r - log p) ≤ Σ r - 1`. -/
theorem gibbs_core {A : Type} [Fintype A] (p r : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (hr : ∀ a, 0 ≤ r a) (hpos : ∀ a, p a ≠ 0 → 0 < r a) :
    ∑ a, p a * (Real.log (r a) - Real.log (p a)) ≤ ∑ a, r a - 1 := by
  have key : ∀ a, p a * (Real.log (r a) - Real.log (p a)) ≤ r a - p a := by
    intro a
    rcases (hp a).eq_or_lt with h0 | h0
    · rw [← h0]; simp [hr a]
    · have hra := hpos a h0.ne'
      have := Real.log_le_sub_one_of_pos (div_pos hra h0)
      rw [Real.log_div hra.ne' h0.ne'] at this
      calc p a * (Real.log (r a) - Real.log (p a)) ≤ p a * (r a / p a - 1) :=
            mul_le_mul_of_nonneg_left this h0.le
        _ = r a - p a := by field_simp
  calc ∑ a, p a * (Real.log (r a) - Real.log (p a)) ≤ ∑ a, (r a - p a) :=
        Finset.sum_le_sum fun a _ => key a
    _ = ∑ a, r a - 1 := by rw [Finset.sum_sub_distrib, hp1]

/-- Entropy is at most log of the size of a set containing the support. -/
theorem entropy_le_log_card {A : Type} [Fintype A] (p : PMF A) (S : Finset A)
    (hS : ∀ a, mass p a ≠ 0 → a ∈ S) :
    finiteEntropy p ≤ logTwo (S.card : ℝ) := by
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sum_mass p
    have h0 : ∀ a, mass p a = 0 := fun a => by
      by_contra ha; have := hS a ha; simp [h] at this
    simp [h0] at this
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
  have g := gibbs_core (mass p) (fun a => if a ∈ S then 1 / (S.card : ℝ) else 0)
    (mass_nonneg p) (sum_mass p) (fun a => by split_ifs <;> positivity)
    (fun a ha => by rw [if_pos (hS a ha)]; positivity)
  have hsum : ∑ a, (if a ∈ S then 1 / (S.card : ℝ) else 0) = 1 := by
    rw [← Finset.sum_filter]; simp; field_simp
  rw [hsum, sub_self] at g
  have expand : ∀ a, mass p a * (Real.log (if a ∈ S then 1 / (S.card : ℝ) else 0) -
      Real.log (mass p a)) = - mass p a * Real.log (S.card : ℝ) - mass p a * Real.log (mass p a) := by
    intro a
    by_cases ha : mass p a = 0
    · simp [ha]
    · rw [if_pos (hS a ha), one_div, Real.log_inv]; ring
  simp only [expand] at g
  have g2 : -∑ a, mass p a * Real.log (mass p a) ≤ Real.log (S.card : ℝ) := by
    have e1 : ∑ a, (-mass p a * Real.log (S.card : ℝ) - mass p a * Real.log (mass p a)) =
        -Real.log (S.card : ℝ) - ∑ a, mass p a * Real.log (mass p a) := by
      rw [Finset.sum_sub_distrib]
      have : ∑ a, -mass p a * Real.log (S.card : ℝ) = -Real.log (S.card : ℝ) := by
        rw [← Finset.sum_mul, Finset.sum_neg_distrib, sum_mass p]; ring
      rw [this]
    rw [e1] at g; linarith
  unfold finiteEntropy FuchsVdGraaf.entropy logTwo
  simp only [Real.logb]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have : -∑ x, mass p x * (Real.log (mass p x) / Real.log 2) =
      (-∑ x, mass p x * Real.log (mass p x)) / Real.log 2 := by
    rw [neg_div, Finset.sum_div]; congr 1; refine Finset.sum_congr rfl fun x _ => ?_; ring
  rw [this]
  exact div_le_div_of_nonneg_right g2 hl2.le

theorem mean_eq {A : Type} [Fintype A] (p : PMF A) (f : A → ℝ) :
    mean p f = ∑ a, mass p a * f a := rfl

theorem ivm_eq {F : Type} [Field F] [Fintype F] {m : ℕ} (p : PMF (Vec F m)) (y : Vec F m) (a : F) :
    innerValueMass p y a = ∑ x, if innerProduct x y = a then mass p x else 0 := by
  unfold innerValueMass; rw [mass_map]

theorem err_eq {F : Type} [Field F] [Fintype F] {m : ℕ} (p q : PMF (Vec F m)) (w : Vec F m → F) :
    mean p (fun x => mean q (fun y => if innerProduct x y = w y then 0 else 1)) =
      ∑ y, mass q y * (1 - innerValueMass p y (w y)) := by
  simp only [mean_eq, ivm_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_sub, mul_one]
  rw [show mass q y - mass q y * ∑ x, (if innerProduct x y = w y then mass p x else 0) =
      ∑ x, (mass q y * mass p x - mass q y * (if innerProduct x y = w y then mass p x else 0)) from by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_mass, mul_one]]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

theorem err_eq' {F : Type} [Field F] [Fintype F] {m : ℕ} (p q : PMF (Vec F m)) (w : Vec F m → F) :
    predictionError p q innerProduct w =
      ∑ y, mass q y * (1 - innerValueMass p y (w y)) := by
  rw [← err_eq]; unfold predictionError
  congr 1; funext x; congr 1; funext y
  by_cases h : innerProduct x y = w y
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem ivm_le_max {F : Type} [Field F] [Fintype F] {m : ℕ} (p : PMF (Vec F m)) (y : Vec F m) (a : F) :
    innerValueMass p y a ≤ (Finset.univ.image (innerValueMass p y)).max' (by simp) :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))

theorem card_gt_one (F : Type) [Field F] [Fintype F] : (1 : ℝ) < (Fintype.card F : ℝ) := by
  exact_mod_cast Fintype.one_lt_card

/-- `E_Y ρ ≥ 1 - q/(q-1) η` for any decoder. -/
theorem adv_ge {F : Type} [Field F] [Fintype F] {m : ℕ} (p q : PMF (Vec F m)) (z : Vec F m → F) :
    1 - (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1) * predictionError p q innerProduct z ≤
      mean q (predictionAdvantage p) := by
  rw [err_eq', mean_eq]
  have hq := card_gt_one F
  set c : ℝ := (Fintype.card F : ℝ)
  have hc : 0 < c - 1 := by linarith
  have e1 : 1 - c / (c - 1) * ∑ y, mass q y * (1 - innerValueMass p y (z y)) =
      ∑ y, mass q y * ((c * innerValueMass p y (z y) - 1) / (c - 1)) := by
    have e2 : ∀ y, mass q y * ((c * innerValueMass p y (z y) - 1) / (c - 1)) =
        mass q y - c / (c - 1) * (mass q y * (1 - innerValueMass p y (z y))) := by
      intro y; field_simp; ring
    rw [Finset.sum_congr rfl fun y _ => e2 y, Finset.sum_sub_distrib, sum_mass, Finset.mul_sum]
  rw [e1]
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (mass_nonneg q y)
  unfold predictionAdvantage
  apply div_le_div_of_nonneg_right _ hc.le
  have := ivm_le_max p y (z y)
  nlinarith

end CZ_PRED

open CaiZhuInfo.Matrix in
theorem solution {F : Type} [Field F] [Fintype F]
    (m : ℕ) (hm : 0 < m) (p q : PMF (Vec F m)) (z : Vec F m → F) :
    (m : ℝ) * logTwo (Fintype.card F) *
      (1 - (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1) *
        predictionError p q innerProduct z) - c₀ ≤
      uniformDivergence p + uniformDivergence q := by
  have h := optimal_prediction_bound m hm p q
  have h2 := CZ_PRED.adv_ge p q z
  have hL : 0 ≤ (m : ℝ) * logTwo (Fintype.card F) := by
    apply mul_nonneg (by positivity)
    unfold logTwo
    exact Real.logb_nonneg (by norm_num) (CZ_PRED.card_gt_one F).le
  nlinarith
