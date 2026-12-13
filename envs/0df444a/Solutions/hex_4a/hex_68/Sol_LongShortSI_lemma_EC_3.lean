-- Prove2me | solution 1 for LongShortSI.lemma_EC_3
-- status  : ACCEPTED   (disprove)
-- author  : @fl-39
-- created : 2026-12-13T20:16:05.57015+00:00
-- url     : https://prove2.me/submissions/5a163e2b-27df-4286-a813-194e9c255c0e

import Mathlib
import Definitions.hex_26.hex_77.Def_LongShortSI_Model
import Definitions.hex_ec.hex_97.Def_LongShortSI_ClosedForms
import Theorems.hex_eb.hex_fe.Thm_LongShortSI_lemma_EC_1
import Theorems.hex_aa.hex_38.Thm_LongShortSI_lemma_EC_2

open scoped NNReal
open LongShortSI

namespace LongShortSI.EC3DisproofAux

noncomputable def resp2C : (Product → ℝ) → (Product → ℝ) → (Product → ℝ) :=
  q2EC2 1 (1 / 2)

noncomputable def price2C : (Product → ℝ) → ℝ≥0 × ℝ≥0 :=
  fun I => ((wEC4 1 (1 / 2) I .A).toNNReal, (wEC4 1 (1 / 2) I .B).toNNReal)

noncomputable def w1C : Product → ℝ := pair (373 / 1000) 0

lemma stage2b_resp2C : Stage2bOptimal 1 (1 / 2) resp2C := by
  intro I hI w2 hw2
  have h := lemma_EC_1 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num) I w2 hI hw2
  exact ⟨h.1, h.2.1⟩

lemma stage2a_price2C : Stage2aNash resp2C price2C := by
  intro I hI
  have h2 := lemma_EC_2 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num) resp2C stage2b_resp2C
  by_cases hex : ∃ i, I i < 1 / (2 * (1 + (1 / 2 : ℝ)))
  · exact (h2.2.2 I hI hex).2.2.1
  · push Not at hex
    have hzero : ∀ w2, Nonneg w2 → ∀ i, resp2C I w2 i = 0 := h2.2.1 I hI hex
    refine ⟨fun yA => ?_, fun yB => ?_⟩
    · unfold stage2Payoff
      have h1 := hzero (pair (yA : ℝ) ((price2C I).2 : ℝ))
        (fun i => by cases i <;> exact NNReal.coe_nonneg _) .A
      have h2' := hzero (pair ((price2C I).1 : ℝ) ((price2C I).2 : ℝ))
        (fun i => by cases i <;> exact NNReal.coe_nonneg _) .A
      rw [h1, h2', mul_zero, mul_zero]
    · unfold stage2Payoff
      have h1 := hzero (pair ((price2C I).1 : ℝ) (yB : ℝ))
        (fun i => by cases i <;> exact NNReal.coe_nonneg _) .B
      have h2' := hzero (pair ((price2C I).1 : ℝ) ((price2C I).2 : ℝ))
        (fun i => by cases i <;> exact NNReal.coe_nonneg _) .B
      rw [h1, h2', mul_zero, mul_zero]

noncomputable def Gfun (I : Product → ℝ) : ℝ :=
  resellerProfit2 1 (1 / 2) I (price2Fun price2C I) (resp2C I (price2Fun price2C I)) -
    (373 / 1000) * I .A

lemma ssResellerTotal_decomp (y : Stock) :
    ssResellerTotal 1 (1 / 2) 0 resp2C price2C w1C y =
      ((marketPrice 1 (1 / 2) y.s1 .A * y.s1 .A - w1C .A * y.s1 .A) +
        (marketPrice 1 (1 / 2) y.s1 .B * y.s1 .B - w1C .B * y.s1 .B)) +
      Gfun y.inv := by
  unfold ssResellerTotal resellerProfit resellerTerm pricesAfter planAfter
    Gfun resellerProfit2 Plan.q1 Plan.s2 w1C
  simp only [pair]
  ring

lemma Ibar_half (x : ℝ) : Ibar 1 (1 / 2) x = (5 / 3 - x) / 4 := by
  unfold Ibar; ring

lemma Ihat_half (x : ℝ) : Ihat 1 (1 / 2) x = (3 / 2 - x) / (7 / 2) := by
  unfold Ihat; ring

lemma wEC4_A_eq (I : Product → ℝ) :
    wEC4 1 (1 / 2) I .A =
      if I .A < Ibar 1 (1 / 2) (I .B) ∧ I .B < Ibar 1 (1 / 2) (I .A) then
        (1 - 1 / 2) * (1 * (2 + 1 / 2) - 2 * (1 + 1 / 2) * (2 * I .A + 1 / 2 * I .B)) / (4 - (1 / 2) ^ 2)
      else if I .A < Ibar 1 (1 / 2) (I .B) ∧ Ibar 1 (1 / 2) (I .A) ≤ I .B ∧ I .B < Ihat 1 (1 / 2) (I .A) then
        (1 - 1 / 2) * (2 * (1 + 1 / 2) * I .B - 1) / (1 / 2)
      else if I .A < Ibar 1 (1 / 2) (I .B) ∧ Ihat 1 (1 / 2) (I .A) ≤ I .B ∧
          2 * (1 / 2) * I .B < 1 - 2 * I .A then
        (1 - 2 * (I .A + 1 / 2 * I .B)) / 2
      else 0 := rfl

lemma wEC4_B_eq (I : Product → ℝ) :
    wEC4 1 (1 / 2) I .B =
      if I .B < Ibar 1 (1 / 2) (I .A) ∧ I .A < Ibar 1 (1 / 2) (I .B) then
        (1 - 1 / 2) * (1 * (2 + 1 / 2) - 2 * (1 + 1 / 2) * (2 * I .B + 1 / 2 * I .A)) / (4 - (1 / 2) ^ 2)
      else if I .B < Ibar 1 (1 / 2) (I .A) ∧ Ibar 1 (1 / 2) (I .B) ≤ I .A ∧ I .A < Ihat 1 (1 / 2) (I .B) then
        (1 - 1 / 2) * (2 * (1 + 1 / 2) * I .A - 1) / (1 / 2)
      else if I .B < Ibar 1 (1 / 2) (I .A) ∧ Ihat 1 (1 / 2) (I .B) ≤ I .A ∧
          2 * (1 / 2) * I .A < 1 - 2 * I .B then
        (1 - 2 * (I .B + 1 / 2 * I .A)) / 2
      else 0 := rfl

lemma q2EC2_A_eq (I w : Product → ℝ) :
    q2EC2 1 (1 / 2) I w .A =
      if w .A ≤ wbar2 1 (1 / 2) (I .A) (w .B) ∧ w .B ≤ wbar2 1 (1 / 2) (I .B) (w .A) then
        (1 * (1 - 1 / 2) - 2 * (1 - (1 / 2) ^ 2) * I .A - w .A + 1 / 2 * w .B) / (2 * (1 - (1 / 2) ^ 2))
      else if w .A ≤ what2 1 (1 / 2) (I .A) (I .B) ∧ wbar2 1 (1 / 2) (I .B) (w .A) < w .B then
        (1 - w .A - 2 * (I .A + 1 / 2 * I .B)) / 2
      else 0 := rfl

lemma q2EC2_B_eq (I w : Product → ℝ) :
    q2EC2 1 (1 / 2) I w .B =
      if w .B ≤ wbar2 1 (1 / 2) (I .B) (w .A) ∧ w .A ≤ wbar2 1 (1 / 2) (I .A) (w .B) then
        (1 * (1 - 1 / 2) - 2 * (1 - (1 / 2) ^ 2) * I .B - w .B + 1 / 2 * w .A) / (2 * (1 - (1 / 2) ^ 2))
      else if w .B ≤ what2 1 (1 / 2) (I .B) (I .A) ∧ wbar2 1 (1 / 2) (I .A) (w .B) < w .A then
        (1 - w .B - 2 * (I .B + 1 / 2 * I .A)) / 2
      else 0 := rfl

/-- Exact evaluation of `Gfun` at the counterexample deviation `(1/1000, 4997/12000)`. -/
lemma Gfun_at_dev : Gfun (pair (1 / 1000) (4997 / 12000)) = 13000069 / 48000000 := by
  set I := pair (1 / 1000 : ℝ) (4997 / 12000)
  have hIA : I .A = 1 / 1000 := rfl
  have hIB : I .B = 4997 / 12000 := rfl
  have hwA : wEC4 1 (1 / 2) I .A = 997 / 4000 := by
    rw [wEC4_A_eq, hIA, hIB, Ibar_half, Ibar_half, Ihat_half]
    norm_num
  have hwB : wEC4 1 (1 / 2) I .B = 0 := by
    rw [wEC4_B_eq, hIA, hIB, Ibar_half, Ibar_half, Ihat_half]
    norm_num
  have hpA : price2Fun price2C I .A = 997 / 4000 := by
    simp only [price2Fun, price2C, pair, hwA]
    exact Real.coe_toNNReal _ (by norm_num)
  have hpB : price2Fun price2C I .B = 0 := by
    simp only [price2Fun, price2C, pair, hwB]
    exact Real.coe_toNNReal _ (by norm_num)
  have hqA : resp2C I (price2Fun price2C I) .A = 997 / 6000 := by
    change q2EC2 1 (1 / 2) I (price2Fun price2C I) .A = 997 / 6000
    rw [q2EC2_A_eq, hIA, hIB, hpA, hpB]
    unfold wbar2 what2
    norm_num
  have hqB : resp2C I (price2Fun price2C I) .B = 0 := by
    change q2EC2 1 (1 / 2) I (price2Fun price2C I) .B = 0
    rw [q2EC2_B_eq, hIA, hIB, hpA, hpB]
    unfold wbar2 what2
    norm_num
  unfold Gfun resellerProfit2 marketPrice
  simp only [Product.other]
  rw [hIA, hIB, hpA, hpB, hqA, hqB]
  norm_num

/-- Upper bound `Gfun (pair 0 b) ≤ 13 / 48` for all `b ≥ 0`. -/
lemma Gfun_zero_le (b : ℝ) (hb : 0 ≤ b) : Gfun (pair 0 b) ≤ 13 / 48 := by
  set I := pair (0 : ℝ) b
  have hIA : I .A = 0 := rfl
  have hIB : I .B = b := rfl
  by_cases h1 : b < 5 / 12
  · -- Region 1: 0 ≤ b < 5/12
    have hwA : wEC4 1 (1 / 2) I .A = (1 / 2) * (5 / 2 - 3 * (1 / 2 * b)) / (15 / 4) := by
      rw [wEC4_A_eq, hIA, hIB, Ibar_half, Ibar_half]
      rw [if_pos ⟨by linarith, by linarith⟩]; ring
    have hwB : wEC4 1 (1 / 2) I .B = (1 / 2) * (5 / 2 - 3 * (2 * b)) / (15 / 4) := by
      rw [wEC4_B_eq, hIA, hIB, Ibar_half, Ibar_half]
      rw [if_pos ⟨by linarith, by linarith⟩]; ring
    have hpA : price2Fun price2C I .A = (5 - 3 * b) / 15 := by
      simp only [price2Fun, price2C, pair, hwA]
      rw [Real.coe_toNNReal _ (by linarith)]; ring
    have hpB : price2Fun price2C I .B = (5 - 12 * b) / 15 := by
      simp only [price2Fun, price2C, pair, hwB]
      rw [Real.coe_toNNReal _ (by linarith)]; ring
    have hqA : resp2C I (price2Fun price2C I) .A = (10 - 6 * b) / 45 := by
      change q2EC2 1 (1 / 2) I (price2Fun price2C I) .A = _
      rw [q2EC2_A_eq, hIA, hIB, hpA, hpB]
      unfold wbar2
      rw [if_pos ⟨by linarith, by linarith⟩]; ring
    have hqB : resp2C I (price2Fun price2C I) .B = (10 - 24 * b) / 45 := by
      change q2EC2 1 (1 / 2) I (price2Fun price2C I) .B = _
      rw [q2EC2_B_eq, hIA, hIB, hpA, hpB]
      unfold wbar2
      rw [if_pos ⟨by linarith, by linarith⟩]; ring
    unfold Gfun resellerProfit2 marketPrice
    simp only [Product.other]
    rw [hIA, hIB, hpA, hpB, hqA, hqB]
    have hId : 13 / 48 - (((1 - ((10 - 6 * b) / 45 + 0) - 1 / 2 * ((10 - 24 * b) / 45 + b)) *
        ((10 - 6 * b) / 45 + 0) - (5 - 3 * b) / 15 * ((10 - 6 * b) / 45)) +
        ((1 - ((10 - 24 * b) / 45 + b) - 1 / 2 * ((10 - 6 * b) / 45 + 0)) *
        ((10 - 24 * b) / 45 + b) - (5 - 12 * b) / 15 * ((10 - 24 * b) / 45)) -
        373 / 1000 * 0) = (5 / 12 - b) * (53 / 180 - 47 / 75 * b) := by ring
    nlinarith
  · push Not at h1
    by_cases h2 : b < 3 / 7
    · -- Region 2A: 5/12 ≤ b < 3/7
      have hwA : wEC4 1 (1 / 2) I .A = 3 * b - 1 := by
        rw [wEC4_A_eq, hIA, hIB, Ibar_half, Ibar_half, Ihat_half]
        rw [if_neg (fun h => by linarith [h.2]), if_pos ⟨by linarith, by linarith, by linarith⟩]; ring
      have hwB : wEC4 1 (1 / 2) I .B = 0 := by
        rw [wEC4_B_eq, hIA, hIB, Ibar_half, Ibar_half, Ihat_half]
        rw [if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.1]),
          if_neg (fun h => by linarith [h.1])]
      have hpA : price2Fun price2C I .A = 3 * b - 1 := by
        simp only [price2Fun, price2C, pair, hwA]
        exact Real.coe_toNNReal _ (by linarith)
      have hpB : price2Fun price2C I .B = 0 := by
        simp only [price2Fun, price2C, pair, hwB]
        exact Real.coe_toNNReal _ le_rfl
      have hqA : resp2C I (price2Fun price2C I) .A = 1 - 2 * b := by
        change q2EC2 1 (1 / 2) I (price2Fun price2C I) .A = _
        rw [q2EC2_A_eq, hIA, hIB, hpA, hpB]
        unfold wbar2
        rw [if_pos ⟨by linarith, by linarith⟩]; ring
      have hqB : resp2C I (price2Fun price2C I) .B = 0 := by
        change q2EC2 1 (1 / 2) I (price2Fun price2C I) .B = _
        rw [q2EC2_B_eq, hIA, hIB, hpA, hpB]
        unfold wbar2
        rw [if_pos ⟨by linarith, by linarith⟩]; ring
      unfold Gfun resellerProfit2 marketPrice
      simp only [Product.other]
      rw [hIA, hIB, hpA, hpB, hqA, hqB]
      have hId : 13 / 48 - (((1 - (1 - 2 * b + 0) - 1 / 2 * (0 + b)) * (1 - 2 * b + 0) -
          (3 * b - 1) * (1 - 2 * b)) +
          ((1 - (0 + b) - 1 / 2 * (1 - 2 * b + 0)) * (0 + b) - 0 * 0) - 373 / 1000 * 0) =
          (b - 5 / 12) * (7 / 4 - 3 * b) := by ring
      nlinarith
    · push Not at h2
      by_cases h3 : b < 1
      · -- Region 3A: 3/7 ≤ b < 1
        have hwA : wEC4 1 (1 / 2) I .A = (1 - b) / 2 := by
          rw [wEC4_A_eq, hIA, hIB, Ibar_half, Ibar_half, Ihat_half]
          rw [if_neg (fun h => by linarith [h.2]), if_neg (fun h => by linarith [h.2.2]),
            if_pos ⟨by linarith, by linarith, by linarith⟩]; ring
        have hwB : wEC4 1 (1 / 2) I .B = 0 := by
          rw [wEC4_B_eq, hIA, hIB, Ibar_half, Ibar_half, Ihat_half]
          rw [if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.1]),
            if_neg (fun h => by linarith [h.1])]
        have hpA : price2Fun price2C I .A = (1 - b) / 2 := by
          simp only [price2Fun, price2C, pair, hwA]
          exact Real.coe_toNNReal _ (by linarith)
        have hpB : price2Fun price2C I .B = 0 := by
          simp only [price2Fun, price2C, pair, hwB]
          exact Real.coe_toNNReal _ le_rfl
        have hqA : resp2C I (price2Fun price2C I) .A = (1 - b) / 4 := by
          change q2EC2 1 (1 / 2) I (price2Fun price2C I) .A = _
          rw [q2EC2_A_eq, hIA, hIB, hpA, hpB]
          unfold wbar2 what2
          by_cases hlt : 1 * (1 - 1 / 2) - 2 * (1 - (1 / 2) ^ 2) * b + 1 / 2 * ((1 - b) / 2) < 0
          · rw [if_neg (fun h => by linarith [h.2]), if_pos ⟨by linarith, hlt⟩]; ring
          · rw [if_pos ⟨by linarith, by linarith⟩]
            have hbeq : b = 3 / 7 := by linarith
            rw [hbeq]; norm_num
        have hqB : resp2C I (price2Fun price2C I) .B = 0 := by
          change q2EC2 1 (1 / 2) I (price2Fun price2C I) .B = _
          rw [q2EC2_B_eq, hIA, hIB, hpA, hpB]
          unfold wbar2 what2
          by_cases hlt : 0 ≤ 1 * (1 - 1 / 2) - 2 * (1 - (1 / 2) ^ 2) * b + 1 / 2 * ((1 - b) / 2)
          · rw [if_pos ⟨hlt, by linarith⟩]
            have hbeq : b = 3 / 7 := by linarith
            rw [hbeq]; norm_num
          · rw [if_neg (fun h => hlt h.1), if_neg (fun h => by linarith [h.2])]
        unfold Gfun resellerProfit2 marketPrice
        simp only [Product.other]
        rw [hIA, hIB, hpA, hpB, hqA, hqB]
        have hId : 13 / 48 - (((1 - ((1 - b) / 4 + 0) - 1 / 2 * (0 + b)) * ((1 - b) / 4 + 0) -
            (1 - b) / 2 * ((1 - b) / 4)) +
            ((1 - (0 + b) - 1 / 2 * ((1 - b) / 4 + 0)) * (0 + b) - 0 * 0) - 373 / 1000 * 0) =
            1 / 240 + 15 / 16 * (b - 7 / 15) ^ 2 := by ring
        nlinarith [sq_nonneg (b - 7 / 15)]
      · -- Dead region: b ≥ 1
        push Not at h3
        have hwA : wEC4 1 (1 / 2) I .A = 0 := by
          rw [wEC4_A_eq, hIA, hIB, Ibar_half, Ibar_half, Ihat_half]
          rw [if_neg (fun h => by linarith [h.2]), if_neg (fun h => by linarith [h.2.2]),
            if_neg (fun h => by linarith [h.2.2])]
        have hwB : wEC4 1 (1 / 2) I .B = 0 := by
          rw [wEC4_B_eq, hIA, hIB, Ibar_half, Ibar_half, Ihat_half]
          rw [if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.1]),
            if_neg (fun h => by linarith [h.1])]
        have hpA : price2Fun price2C I .A = 0 := by
          simp only [price2Fun, price2C, pair, hwA]
          exact Real.coe_toNNReal _ le_rfl
        have hpB : price2Fun price2C I .B = 0 := by
          simp only [price2Fun, price2C, pair, hwB]
          exact Real.coe_toNNReal _ le_rfl
        have hqA : resp2C I (price2Fun price2C I) .A = 0 := by
          change q2EC2 1 (1 / 2) I (price2Fun price2C I) .A = _
          rw [q2EC2_A_eq, hIA, hIB, hpA, hpB]
          unfold wbar2 what2
          by_cases hlt : 0 ≤ 1 * (1 - 1 / 2) - 2 * (1 - (1 / 2) ^ 2) * b + 1 / 2 * 0
          · linarith
          · rw [if_neg (fun h => hlt h.2)]
            by_cases h1b : 0 ≤ 1 - 2 * (0 + 1 / 2 * b)
            · rw [if_pos ⟨h1b, by linarith⟩]; linarith
            · rw [if_neg (fun h => h1b h.1)]
        have hqB : resp2C I (price2Fun price2C I) .B = 0 := by
          change q2EC2 1 (1 / 2) I (price2Fun price2C I) .B = _
          rw [q2EC2_B_eq, hIA, hIB, hpA, hpB]
          unfold wbar2 what2
          rw [if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.1])]
        unfold Gfun resellerProfit2 marketPrice
        simp only [Product.other]
        rw [hIA, hIB, hpA, hpB, hqA, hqB]
        nlinarith

end LongShortSI.EC3DisproofAux

theorem solution :
    ¬ (∀ (a d h : ℝ), 0 < a → 0 ≤ d → d < 1 → 0 ≤ h →
      ∀ (resp2 : (Product → ℝ) → (Product → ℝ) → (Product → ℝ))
        (price2 : (Product → ℝ) → ℝ≥0 × ℝ≥0),
        Stage2bOptimal a d resp2 → Stage2aNash resp2 price2 →
        (∀ wj, 0 ≤ wj → wbarSS1 a d h wj ≤ wbbar1 a d wj) ∧
        ∀ w1 : Product → ℝ, Nonneg w1 → (∀ i, w1 i ≤ wbbar1 a d (w1 i.other)) →
          (∃ y, Period1BestResponse a d h resp2 price2 w1 y) ∧
          ∀ y, Period1BestResponse a d h resp2 price2 w1 y →
            (∀ i, y.s1 i = s1EC6 a d (w1 i) (w1 i.other)) ∧
            ((∀ i, w1 i < wbarSS1 a d h (w1 i.other)) → ∀ i, 0 < y.inv i) ∧
            (∀ i, wbarSS1 a d h (w1 i.other) < w1 i →
              y.inv i = 0 ∧
              (0 < y.inv i.other ↔ w1 i.other < a * (3 - d) * (1 - d) / (2 - d) ^ 2 - h))) := by
  open LongShortSI.EC3DisproofAux in
  intro hEC3
  have hspec := (hEC3 1 (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) le_rfl
    resp2C price2C stage2b_resp2C stage2a_price2C).2 w1C
    (fun i => by cases i <;> unfold w1C pair <;> norm_num)
    (fun i => by cases i <;> unfold w1C wbbar1 pair Product.other <;> norm_num)
  rcases hspec.1 with ⟨y, hy⟩
  have hgt : wbarSS1 1 (1 / 2) 0 (w1C .B) < w1C .A := by
    unfold wbarSS1 w1C pair; norm_num
  have hinvA : y.inv .A = 0 := ((hspec.2 y hy).2.2 .A hgt).1
  set z : Stock := ⟨y.s1, pair (1 / 1000) (4997 / 12000)⟩
  have hz_feas : z.Feasible := fun i => by
    cases i
    · exact ⟨(hy.1 .A).1, by simp only [z, pair]; norm_num⟩
    · exact ⟨(hy.1 .B).1, by simp only [z, pair]; norm_num⟩
  have hle := hy.2 z hz_feas
  rw [ssResellerTotal_decomp z, ssResellerTotal_decomp y] at hle
  have hG_le : Gfun (pair (1 / 1000) (4997 / 12000)) ≤ Gfun y.inv := by linarith
  have hy_inv_eq : y.inv = pair 0 (y.inv .B) := by
    funext i; cases i
    · exact hinvA
    · rfl
  rw [hy_inv_eq] at hG_le
  have h1 := Gfun_at_dev
  have h2 := Gfun_zero_le (y.inv .B) (hy.1 .B).2
  linarith
