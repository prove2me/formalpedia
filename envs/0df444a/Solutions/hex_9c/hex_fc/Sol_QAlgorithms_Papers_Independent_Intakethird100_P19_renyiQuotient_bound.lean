-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P19.renyiQuotient_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:20:01.96482+00:00
-- url     : https://prove2.me/submissions/a85daa8d-5ba0-4fe2-9935-14bb3ad22a23

import Definitions.hex_79.hex_1e.Def_QAlgorithms_Papers_Independent_Intakethird100_P19
import Theorems.hex_95.hex_97.Thm_QAlgorithms_Papers_Independent_Intakethird100_P19_powerQuotient_bound
set_option maxHeartbeats 1200000
noncomputable section

open QAlgorithms QAlgorithms.Entanglement Filter

open scoped Matrix ComplexOrder ComplexConjugate ENNReal

attribute [local instance] Classical.propDecidable Classical.decEq

open QAlgorithms.Papers.Independent.Intakethird100.P19

open QAlgorithms.Papers.Independent.Information100.P21 (Op FiniteLOCC)

open QAlgorithms.Papers.Independent.Information100.P19 (Bip)

open QAlgorithms.Papers.Independent.Information100.P69 (CP)

open QAlgorithms.Papers.Independent.Information100.P71 (supportPower SupportIncluded)

open QAlgorithms.Papers.Independent.Dependency50.P19 (epr)

/-- Lemma 24, PDF p.29: the off-diagonal quotient, with alpha=2 excluded. -/
theorem solution (alpha p q : ℝ)
    (ha : (0 < alpha ∧ alpha < 1) ∨ (1 < alpha ∧ alpha < 2))
    (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1) (hne : p ≠ q) :
    Real.sqrt (p * q) / (1 - alpha) *
      ((Real.rpow p ((1 - alpha) / alpha) - Real.rpow q ((1 - alpha) / alpha)) /
        (Real.rpow p (1 / alpha) - Real.rpow q (1 / alpha))) ≤ 1 := by
  have hα : 0 < alpha := by rcases ha with h | h <;> linarith [h.1]
  have hr : (-1 < 1-alpha ∧ 1-alpha < 0) ∨ (0 < 1-alpha ∧ 1-alpha < 1) := by
    rcases ha with h | h
    · right; constructor <;> linarith [h.1,h.2]
    · left; constructor <;> linarith [h.1,h.2]
  have ht : 0 < 1/alpha := by positivity
  let x := Real.rpow p (1/alpha)
  let y := Real.rpow q (1/alpha)
  have hxy : x ≠ y := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact (Real.rpow_lt_rpow hp.le h ht).ne
    · exact (Real.rpow_lt_rpow hq.le h ht).ne'
  have bound := powerQuotient_bound x y (1-alpha) (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos hq _) hxy hr
  have powers (z : ℝ) (hz : 0 < z) : Real.rpow (Real.rpow z (1/alpha)) (1-alpha) = Real.rpow z ((1-alpha)/alpha) := by
    change (z ^ (1/alpha)) ^ (1-alpha) = z ^ ((1-alpha)/alpha)
    rw [← Real.rpow_mul hz.le]; congr 1; ring
  have root : Real.sqrt (x*y) = Real.rpow (Real.sqrt (p*q)) (1/alpha) := by
    change Real.sqrt (p ^ (1/alpha) * q ^ (1/alpha)) = (Real.sqrt (p*q)) ^ (1/alpha)
    rw [←Real.mul_rpow hp.le hq.le,Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,←Real.rpow_mul (mul_pos hp hq).le,←Real.rpow_mul (mul_pos hp hq).le]
    congr 1; ring
  have hpos : 0 < Real.sqrt (p*q) := Real.sqrt_pos.2 (mul_pos hp hq)
  change (1/(1-alpha))*((Real.rpow x (1-alpha)-Real.rpow y (1-alpha))/(x-y)) ≤ (Real.sqrt (x*y))^(1-alpha-1) at bound
  change Real.sqrt (x*y) = (Real.sqrt (p*q))^(1/alpha) at root
  have scaled := mul_le_mul_of_nonneg_left bound hpos.le
  rw [root, ←Real.rpow_mul hpos.le, show 1/alpha*(1-alpha-1)= -1 by field_simp [hα.ne'] <;> ring, Real.rpow_neg_one, mul_inv_cancel₀ hpos.ne'] at scaled
  change Real.sqrt (p*q) * (1/(1-alpha)*((Real.rpow (Real.rpow p (1/alpha)) (1-alpha)-Real.rpow (Real.rpow q (1/alpha)) (1-alpha))/(x-y))) ≤ 1 at scaled
  rw [powers p hp,powers q hq] at scaled
  calc
    _ = Real.sqrt (p*q) * (1/(1-alpha)*((Real.rpow p ((1-alpha)/alpha)-Real.rpow q ((1-alpha)/alpha))/(x-y))) := by dsimp only [x,y]; ring
    _ ≤ 1 := scaled
