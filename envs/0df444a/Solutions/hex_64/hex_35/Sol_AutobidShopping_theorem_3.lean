-- Prove2me | solution 1 for AutobidShopping.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:34:11.295789+00:00
-- url     : https://prove2.me/submissions/fdd4a123-d8b1-4c77-a84a-b313e6dcab72

import Theorems.hex_13.hex_55.Thm_AutobidShopping_claim_2
import Theorems.hex_d9.hex_f7.Thm_AutobidShopping_claim_3
import Theorems.hex_57.hex_38.Thm_AutobidShopping_example_2
import Mathlib
import Definitions.hex_3d.hex_d2.Def_AutobidShopping_Model
import Definitions.hex_b8.hex_47.Def_AutobidShopping_Payments
import Definitions.hex_cf.hex_53.Def_AutobidShopping_Equilibrium

open AutobidShopping Filter Topology
theorem solution :
    (∀ {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ), IsInstance v c →
      ∀ (A : ℝ) (M : Mechanism) (α : Fin n → ℝ) (π : Alloc n m → ℝ),
        IsAutobidEq v c A M α π → optWelfare v c ≤ 2 * expect π (welfare v c)) ∧
    (∀ (M : Mechanism) (δ : ℝ), 0 < δ →
      ∃ (n m K : ℕ) (v : Item n m → ℝ) (c : Fin K → ℝ) (A : ℝ) (α : Fin n → ℝ)
        (π : Alloc n m → ℝ),
        IsInstance v c ∧ IsAutobidEq v c A M α π ∧ 0 < expect π (welfare v c) ∧
          (2 - δ) * expect π (welfare v c) < optWelfare v c) := by
  classical
  constructor
  · intro n m K v c hI A M α π h
    have hroi := claim_2 v c hI A M α π h
    have hrev : expect π (revenue M c (uniformBids α v)) =
        ∑ i, expPayment M c (uniformBids α v) π i := by
      simp only [expect, revenue, expPayment, Finset.mul_sum]
      exact Finset.sum_comm
    have bound := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
      show π a * optWelfare v c ≤ π a * (welfare v c a + revenue M c (uniformBids α v) a) from by
        by_cases hz : π a = 0
        · simp [hz]
        · exact mul_le_mul_of_nonneg_left
            (claim_3 v c hI M α (fun i => (h.1 i).1) a (h.2.2.1 a hz)) (h.2.1.1 a))
    rw [← Finset.sum_mul, h.2.1.2, one_mul] at bound
    simp only [mul_add, Finset.sum_add_distrib] at bound
    change optWelfare v c ≤ expect π (welfare v c) + expect π (revenue M c (uniformBids α v)) at bound
    linarith
  · intro M δ hd
    obtain ⟨K,hK⟩ := exists_nat_gt (max 1 (3 / δ))
    have hk : 1 < (K : ℝ) := (le_max_left ..).trans_lt hK
    have hkd : 3 < (K : ℝ) * δ := (div_lt_iff₀ hd).mp ((le_max_right ..).trans_lt hK)
    let ε := 1 / (K : ℝ)
    have he : 0 < ε := by dsimp [ε]; positivity
    have he' : ε ≤ 1 := (div_le_one (by linarith)).2 hk.le
    obtain ⟨hi, _, _, _, _, hm, hw, ho, _⟩ := example_2 K (by exact_mod_cast hk.le) ε he he'
    refine ⟨2,K,K,_,_,_,_,_,hi,(hm M).1,?_,?_⟩
    · rw [hw]; positivity
    · rw [hw,ho]
      have hv : (K : ℝ) * ε = 1 := by dsimp [ε]; field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hk.le) he.le,
        mul_nonneg hd.le (mul_nonneg (sub_nonneg.mpr hk.le) he.le)]
