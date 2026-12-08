-- Prove2me | solution 1 for SupplierLearning.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T19:37:05.607631+00:00
-- url     : https://prove2.me/submissions/cc9747b0-a461-4e62-b544-d28c4b7609ac

import Definitions.hex_a4.hex_1e.Def_SupplierLearning_Params
import Definitions.hex_db.hex_52.Def_SupplierLearning_Params_Standing
import Definitions.hex_fa.hex_74.Def_SupplierLearning_Params_kappa
import Definitions.hex_f6.hex_3a.Def_SupplierLearning_Params_U
import Definitions.hex_24.hex_3a.Def_SupplierLearning_Params_Feasible
import Definitions.hex_1f.hex_88.Def_SupplierLearning_Params_IsOptimal
import Definitions.hex_2e.hex_20.Def_SupplierLearning_Params_rent
import Definitions.hex_49.hex_bc.Def_SupplierLearning_Params_marginalRent
import Definitions.hex_72.hex_04.Def_SupplierLearning_Params_Candidate
import Definitions.hex_3a.hex_f6.Def_SupplierLearning_Params_SecondOrder
import Definitions.hex_3e.hex_c2.Def_SupplierLearning_Params_FirstBestAdmissible
import Definitions.hex_0f.hex_a9.Def_SupplierLearning_Params_contractStar
import Definitions.hex_0f.hex_20.Def_SupplierLearning_Params_printedContract
import Definitions.hex_22.hex_a1.Def_SupplierLearning_Params_PrintedRentCondition
import Theorems.hex_c9.hex_33.Thm_SupplierLearning_lemma_1_b
import Theorems.hex_13.hex_7d.Thm_SupplierLearning_claim_2
import Theorems.hex_d2.hex_bd.Thm_SupplierLearning_deferred_payment
import Theorems.hex_04.hex_90.Thm_SupplierLearning_lowest_rent
import Theorems.hex_c9.hex_56.Thm_SupplierLearning_period_two_single
import Theorems.hex_2c.hex_96.Thm_SupplierLearning_period_two_double
import Theorems.hex_d6.hex_97.Thm_SupplierLearning_kink_and_position
import Theorems.hex_7f.hex_ff.Thm_SupplierLearning_implementability

open SupplierLearning

namespace Proposition1Proof

private lemma one_sub_nu_pos {P : Params} (hP : P.Standing) : 0 < 1 - P.ν := by
  linarith [hP.ν_lt_one]

private lemma one_sub_rho_pos {P : Params} (hP : P.Standing) : 0 < 1 - P.ρ := by
  linarith [hP.ρ_lt_one]

private lemma kappa_pos {P : Params} (hP : P.Standing) : 0 < P.kappa :=
  div_pos hP.ν_pos (one_sub_nu_pos hP)

private lemma deltaC_pos {P : Params} (hP : P.Standing) : 0 < P.deltaC := by
  unfold Params.deltaC; linarith [hP.cost_lt]

private lemma firstBestTwo_sub_eq (P : Params) (hSO : P.SecondOrder) :
    P.firstBestTwo .l true - P.firstBestTwo .l false = P.rl / 2 * P.firstBestOne .l := by
  unfold Params.firstBestTwo Params.firstBestOne Params.cost Params.rate outcomeValue
  dsimp only
  simp only [mul_one, mul_zero, zero_mul, add_zero, sub_zero]
  have hden : 4 - P.δ * P.ρ * P.rl ^ 2 ≠ 0 := ne_of_gt (by linarith [hSO.learning])
  apply mul_left_cancel₀ hden
  have h1 : (4 - P.δ * P.ρ * P.rl ^ 2) *
      ((2 * (P.a₂ - P.cl) + P.rl * (P.a₁ - P.cl)) / (4 - P.δ * P.ρ * P.rl ^ 2)) =
      2 * (P.a₂ - P.cl) + P.rl * (P.a₁ - P.cl) := mul_div_cancel₀ _ hden
  have h2 : (4 - P.δ * P.ρ * P.rl ^ 2) *
      ((2 * (P.a₁ - P.cl) + P.δ * P.ρ * P.rl * (P.a₂ - P.cl)) / (4 - P.δ * P.ρ * P.rl ^ 2)) =
      2 * (P.a₁ - P.cl) + P.δ * P.ρ * P.rl * (P.a₂ - P.cl) := mul_div_cancel₀ _ hden
  linear_combination h1 - P.rl / 2 * h2

private lemma firstBestTwo_le (P : Params) (hP : P.Standing) (hSO : P.SecondOrder)
    (hFB : P.FirstBestAdmissible) :
    P.firstBestTwo .l false ≤ P.firstBestTwo .l true := by
  have h := firstBestTwo_sub_eq P hSO
  have hpos : 0 ≤ P.rl / 2 * P.firstBestOne .l :=
    mul_nonneg (div_nonneg (le_of_lt hP.rl_pos) (by norm_num)) hFB.q₁_nonneg
  linarith

private lemma candidate_zy_and_periodTwo {P : Params} {q y z : ℝ} (hC : P.Candidate q y z) :
    z ≤ y ∧ y = P.periodTwoHigh q ∧ z = P.periodTwoLow q := by
  unfold Params.periodTwoHigh Params.periodTwoLow
  rcases hC.period_two with ⟨hlt, rfl, rfl⟩ | ⟨hle, rfl, rfl⟩
  · exact ⟨le_of_lt hlt, by simp [hlt], by simp [hlt]⟩
  · exact ⟨le_rfl, by simp [not_lt.2 hle], by simp [not_lt.2 hle]⟩

private lemma rent_eq_rentBound {P : Params} {q y z : ℝ} (hzy : z ≤ y) :
    P.rent q y z = P.rentBound q y z := by
  unfold Params.rent Params.rentBound Params.rentFloor Params.deltaC Params.deltaR
  by_cases hk : P.ch - P.rh * q ≤ P.cl
  · simp only [if_pos hk]
    have hle : (P.ch - P.cl - P.rh * q) * (y - z) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.2 hzy)
    rw [max_eq_left hle]; ring
  · simp only [if_neg hk]
    have hge : 0 ≤ (P.ch - P.cl - P.rh * q) * (y - z) :=
      mul_nonneg (by linarith) (sub_nonneg.2 hzy)
    rw [max_eq_right hge]; ring

private lemma rent_pos {P : Params} (hP : P.Standing) {q y z : ℝ} (hC : P.Candidate q y z) :
    0 < P.rent q y z := by
  have hzy := (candidate_zy_and_periodTwo hC).1
  rw [rent_eq_rentBound hzy]
  unfold Params.rentBound
  have hmax : 0 ≤ P.δ * (1 - P.ρ) * max 0 ((P.deltaC - P.rh * q) * (y - z)) :=
    mul_nonneg (mul_nonneg (le_of_lt hP.δ_pos) (le_of_lt (one_sub_rho_pos hP))) (le_max_left _ _)
  unfold Params.rentFloor
  have hΔ : 0 < P.deltaC := deltaC_pos hP
  have hcap : 0 ≤ P.deltaC + P.deltaR * q := by
    unfold Params.deltaC Params.deltaR; linarith [hC.capacity]
  have hy0 : 0 ≤ y := le_trans hC.z_nonneg hzy
  have h3 : 0 ≤ P.δ * (1 - P.ρ) * P.deltaC * z :=
    mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hP.δ_pos) (le_of_lt (one_sub_rho_pos hP)))
      (le_of_lt hΔ)) hC.z_nonneg
  rcases eq_or_lt_of_le hC.q_nonneg with hq0 | hqpos
  · have hypos : 0 < y := by linarith [hC.pos]
    rw [← hq0] at hmax ⊢
    have h2 : 0 < P.δ * P.ρ * (P.deltaC + P.deltaR * 0) * y := by
      simp only [mul_zero, add_zero]
      exact mul_pos (mul_pos (mul_pos hP.δ_pos hP.ρ_pos) hΔ) hypos
    linarith
  · have h1 : 0 < P.deltaC * q := mul_pos hΔ hqpos
    have h2 : 0 ≤ P.δ * P.ρ * (P.deltaC + P.deltaR * q) * y :=
      mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hP.δ_pos) (le_of_lt hP.ρ_pos)) hcap) hy0
    linarith

-- Buyer payoff identity for any contract with outcome-IC
private lemma termBuyerPayoff_eq_sub_U {P : Params} {φ : Contract}
    (hic : ∀ θ Λ Λ', P.stagePayoff θ Λ (φ θ) Λ' ≤ P.stagePayoff θ Λ (φ θ) Λ) (θ : SupplierType) :
    P.termBuyerPayoff (φ θ) =
      P.typeSurplus θ (φ θ).q₁ ((φ θ).q₂ true) ((φ θ).q₂ false) - P.U φ θ := by
  unfold Params.termBuyerPayoff Params.typeSurplus Params.U Params.supplierPayoff
    Params.expectOutcome
  dsimp only
  have hT : max (P.stagePayoff θ true (φ θ) false) (P.stagePayoff θ true (φ θ) true) =
      P.stagePayoff θ true (φ θ) true := max_eq_right (hic θ true false)
  have hF : max (P.stagePayoff θ false (φ θ) false) (P.stagePayoff θ false (φ θ) true) =
      P.stagePayoff θ false (φ θ) false := max_eq_left (hic θ false true)
  rw [hT, hF]
  unfold Params.stagePayoff Params.learnedCost outcomeValue
  simp only [mul_one, mul_zero, sub_zero]
  ring

private lemma buyerPayoff_eq_of_ic {P : Params} {φ : Contract}
    (hic : ∀ θ Λ Λ', P.stagePayoff θ Λ (φ θ) Λ' ≤ P.stagePayoff θ Λ (φ θ) Λ) :
    P.buyerPayoff φ =
      P.ν * (P.typeSurplus .l (φ .l).q₁ ((φ .l).q₂ true) ((φ .l).q₂ false) - P.U φ .l) +
      (1 - P.ν) * (P.typeSurplus .h (φ .h).q₁ ((φ .h).q₂ true) ((φ .h).q₂ false) - P.U φ .h) := by
  unfold Params.buyerPayoff Params.expectType
  dsimp only
  rw [termBuyerPayoff_eq_sub_U hic .l, termBuyerPayoff_eq_sub_U hic .h]

-- Period-2 optimality at q = 0 without requiring z' ≤ y'
private lemma reducedObjective_zero_le (P : Params) (hP : P.Standing) (y' z' : ℝ) :
    P.reducedObjective 0 y' z' ≤ P.reducedValue 0 ∧
      (P.reducedObjective 0 y' z' = P.reducedValue 0 →
        y' = P.periodTwoHigh 0 ∧ z' = P.periodTwoLow 0) := by
  have hnk : ¬ (P.ch ≤ P.cl) := by linarith [hP.cost_lt]
  have hlt : P.separatingHigh 0 < P.separatingLow 0 := by
    unfold Params.separatingHigh Params.separatingLow
    simp only [mul_zero, add_zero, sub_zero, if_neg hnk]
    have hpos : 0 < 1 / 2 * P.kappa * (1 / P.ρ) * P.deltaC :=
      mul_pos (mul_pos (mul_pos (by norm_num) (kappa_pos hP)) (one_div_pos.2 hP.ρ_pos))
        (deltaC_pos hP)
    linarith
  have hp1 : P.periodTwoHigh 0 = P.poolingQuantity 0 := by
    unfold Params.periodTwoHigh; simp [not_lt.2 (le_of_lt hlt)]
  have hp2 : P.periodTwoLow 0 = P.poolingQuantity 0 := by
    unfold Params.periodTwoLow; simp [not_lt.2 (le_of_lt hlt)]
  set y0 := P.poolingQuantity 0
  have hy0_eq : y0 = (P.a₂ - P.ch - P.kappa * P.deltaC) / 2 := by
    unfold y0 Params.poolingQuantity; ring
  have hF0 : P.reducedValue 0 = P.δ * y0 ^ 2 := by
    unfold Params.reducedValue
    rw [hp1, hp2]
    unfold Params.reducedObjective Params.typeSurplus Params.rentBound Params.rentFloor
      Params.cost Params.rate
    dsimp only
    have hmax : max (0 : ℝ) ((P.deltaC - P.rh * 0) * (y0 - y0)) = 0 := by simp
    rw [hmax]
    linear_combination -2 * P.δ * y0 * hy0_eq
  have hsq : P.typeSurplus .h 0 y' z' - P.kappa * P.rentFloor 0 y' z' =
      P.δ * y0 ^ 2 - P.δ * P.ρ * (y' - y0) ^ 2 - P.δ * (1 - P.ρ) * (z' - y0) ^ 2 := by
    unfold Params.typeSurplus Params.rentFloor Params.cost Params.rate
    dsimp only
    linear_combination -2 * P.δ * (P.ρ * y' + (1 - P.ρ) * z') * hy0_eq
  have hpen : 0 ≤ P.kappa * (P.δ * (1 - P.ρ) * max 0 ((P.deltaC - P.rh * 0) * (y' - z'))) :=
    mul_nonneg (le_of_lt (kappa_pos hP))
      (mul_nonneg (mul_nonneg (le_of_lt hP.δ_pos) (le_of_lt (one_sub_rho_pos hP))) (le_max_left _ _))
  have hobj_eq : P.reducedObjective 0 y' z' =
      P.typeSurplus .h 0 y' z' - P.kappa * P.rentFloor 0 y' z' -
        P.kappa * (P.δ * (1 - P.ρ) * max 0 ((P.deltaC - P.rh * 0) * (y' - z'))) := by
    unfold Params.reducedObjective Params.rentBound; ring
  have h1 : 0 ≤ P.δ * P.ρ * (y' - y0) ^ 2 :=
    mul_nonneg (mul_nonneg (le_of_lt hP.δ_pos) (le_of_lt hP.ρ_pos)) (sq_nonneg _)
  have h2 : 0 ≤ P.δ * (1 - P.ρ) * (z' - y0) ^ 2 :=
    mul_nonneg (mul_nonneg (le_of_lt hP.δ_pos) (le_of_lt (one_sub_rho_pos hP))) (sq_nonneg _)
  rw [hF0, hobj_eq, hsq]
  constructor
  · linarith
  · intro heq
    have hsum0 : P.δ * P.ρ * (y' - y0) ^ 2 + P.δ * (1 - P.ρ) * (z' - y0) ^ 2 = 0 := by linarith
    have hy0' : P.δ * P.ρ * (y' - y0) ^ 2 = 0 := by linarith
    have hz0' : P.δ * (1 - P.ρ) * (z' - y0) ^ 2 = 0 := by linarith
    have hy_eq : y' = y0 := by
      have hsq0 : (y' - y0) ^ 2 = 0 :=
        (mul_eq_zero.1 hy0').resolve_left (ne_of_gt (mul_pos hP.δ_pos hP.ρ_pos))
      linarith [sq_eq_zero_iff.1 hsq0]
    have hz_eq : z' = y0 := by
      have hsq0 : (z' - y0) ^ 2 = 0 :=
        (mul_eq_zero.1 hz0').resolve_left (ne_of_gt (mul_pos hP.δ_pos (one_sub_rho_pos hP)))
      linarith [sq_eq_zero_iff.1 hsq0]
    exact ⟨by rw [hp1, hy_eq], by rw [hp2, hz_eq]⟩

-- Period-2 optimality for any feasible contract's type-h quantities
private lemma feasible_reducedObjective_le (P : Params) (hP : P.Standing) {φ : Contract}
    (hφ : P.Feasible φ) :
    let q' := (φ .h).q₁
    let y' := (φ .h).q₂ true
    let z' := (φ .h).q₂ false
    P.reducedObjective q' y' z' ≤ P.reducedValue q' ∧
      (P.reducedObjective q' y' z' = P.reducedValue q' →
        y' = P.periodTwoHigh q' ∧ z' = P.periodTwoLow q') := by
  dsimp only
  rcases eq_or_lt_of_le (hφ.q₁_nonneg .h) with hq0 | hqpos
  · rw [← hq0]; exact reducedObjective_zero_le P hP _ _
  · have hzy : (φ .h).q₂ false ≤ (φ .h).q₂ true :=
      SupplierLearning.claim_2 P hP hφ .h hqpos
    unfold Params.reducedValue Params.periodTwoHigh Params.periodTwoLow
    by_cases hk : P.ch - P.rh * (φ .h).q₁ ≤ P.cl
    · have ⟨h1, h2, _⟩ := SupplierLearning.period_two_single P hP hk
      split_ifs with hsep
      · exact (h1 hsep).2 _ _ hzy
      · exact (h2 (not_lt.1 hsep)).2 _ _ hzy
    · push Not at hk
      have ⟨h1, h2, _⟩ := SupplierLearning.period_two_double P hP (hφ.q₁_nonneg .h) hk
      split_ifs with hsep
      · exact (h1 hsep).2 _ _ hzy
      · exact (h2 (not_lt.1 hsep)).2 _ _ hzy

-- Corrected low term: outcome-IC and equilibrium utility
private lemma correctedLowTerm_props (P : Params) (hP : P.Standing) (hSO : P.SecondOrder)
    (hFB : P.FirstBestAdmissible) (u : ℝ) {φ : Contract} (hφl : φ .l = P.correctedLowTerm u) :
    (∀ Λ Λ', P.stagePayoff .l Λ (φ .l) Λ' ≤ P.stagePayoff .l Λ (φ .l) Λ) ∧
    P.U φ .l = u := by
  have hzy : P.firstBestTwo .l false ≤ P.firstBestTwo .l true := firstBestTwo_le P hP hSO hFB
  have hic : ∀ Λ Λ', P.stagePayoff .l Λ (φ .l) Λ' ≤ P.stagePayoff .l Λ (φ .l) Λ := by
    intro Λ Λ'
    rw [hφl]
    unfold Params.stagePayoff Params.learnedCost Params.correctedLowTerm Params.cost Params.rate
      outcomeValue
    cases Λ <;> cases Λ' <;> simp only [mul_one, mul_zero, sub_zero]
    · exact le_rfl
    · linarith
    · have hmul : 0 ≤ P.rl * P.firstBestOne .l * (P.firstBestTwo .l true - P.firstBestTwo .l false) :=
        mul_nonneg (mul_nonneg (le_of_lt hP.rl_pos) hFB.q₁_nonneg) (sub_nonneg.2 hzy)
      linarith
    · exact le_rfl
  refine ⟨hic, ?_⟩
  unfold Params.U Params.supplierPayoff Params.expectOutcome
  dsimp only
  have hT : max (P.stagePayoff .l true (φ .l) false) (P.stagePayoff .l true (φ .l) true) =
      P.stagePayoff .l true (φ .l) true := max_eq_right (hic true false)
  have hF : max (P.stagePayoff .l false (φ .l) false) (P.stagePayoff .l false (φ .l) true) =
      P.stagePayoff .l false (φ .l) false := max_eq_left (hic false true)
  rw [hT, hF, hφl]
  unfold Params.stagePayoff Params.learnedCost Params.correctedLowTerm Params.cost Params.rate
    outcomeValue
  simp only [mul_one, mul_zero, sub_zero]
  ring

-- Printed low term: outcome-IC, equilibrium utility, and type-h deviation payoff
private lemma printedLowTerm_props (P : Params) (hP : P.Standing) (hSO : P.SecondOrder)
    (hFB : P.FirstBestAdmissible) (u : ℝ) {φ : Contract} (hφl : φ .l = P.printedLowTerm u) :
    (∀ Λ Λ', P.stagePayoff .l Λ (φ .l) Λ' ≤ P.stagePayoff .l Λ (φ .l) Λ) ∧
    P.U φ .l = u ∧
    P.supplierPayoff φ .h .l =
      u - (P.deltaC * P.firstBestOne .l + P.δ * P.deltaC * P.firstBestTwo .l false +
        P.δ * P.ρ * P.firstBestOne .l * P.firstBestTwo .l false * P.deltaR) := by
  set ql := P.firstBestOne .l
  set yl := P.firstBestTwo .l true
  set zl := P.firstBestTwo .l false
  have hzy : zl ≤ yl := firstBestTwo_le P hP hSO hFB
  have hrlq : 0 ≤ P.rl * ql := mul_nonneg (le_of_lt hP.rl_pos) hFB.q₁_nonneg
  have hic : ∀ Λ Λ', P.stagePayoff .l Λ (φ .l) Λ' ≤ P.stagePayoff .l Λ (φ .l) Λ := by
    intro Λ Λ'
    rw [hφl]
    unfold Params.stagePayoff Params.learnedCost Params.printedLowTerm Params.cost Params.rate
      outcomeValue
    cases Λ <;> cases Λ' <;> simp only [mul_one, mul_zero, sub_zero]
    · exact le_rfl
    · have : 0 ≤ P.rl * ql * (yl - zl) := mul_nonneg hrlq (sub_nonneg.2 hzy)
      linarith
    · linarith
    · exact le_rfl
  have hU : P.U φ .l = u := by
    unfold Params.U Params.supplierPayoff Params.expectOutcome
    dsimp only
    have hT : max (P.stagePayoff .l true (φ .l) false) (P.stagePayoff .l true (φ .l) true) =
        P.stagePayoff .l true (φ .l) true := max_eq_right (hic true false)
    have hF : max (P.stagePayoff .l false (φ .l) false) (P.stagePayoff .l false (φ .l) true) =
        P.stagePayoff .l false (φ .l) false := max_eq_left (hic false true)
    rw [hT, hF, hφl]
    unfold Params.stagePayoff Params.learnedCost Params.printedLowTerm Params.cost Params.rate
      outcomeValue
    simp only [mul_one, mul_zero, sub_zero]
    ring
  have hdev : P.supplierPayoff φ .h .l =
      u - (P.deltaC * ql + P.δ * P.deltaC * zl + P.δ * P.ρ * ql * zl * P.deltaR) := by
    unfold Params.supplierPayoff Params.expectOutcome
    rw [hφl]
    unfold Params.stagePayoff Params.learnedCost Params.printedLowTerm Params.cost Params.rate
      outcomeValue Params.deltaC Params.deltaR
    simp only [mul_one, mul_zero, sub_zero]
    have hcap : 0 ≤ (P.ch - P.cl + (P.rl - P.rh) * ql) * (yl - zl) :=
      mul_nonneg (by linarith [hFB.capacity]) (sub_nonneg.2 hzy)
    have hmaxT : max (P.cl * zl - (P.ch - P.rh * ql) * zl)
        ((P.cl - P.rl * ql) * yl + P.rl * ql * zl - (P.ch - P.rh * ql) * yl) =
        P.cl * zl - (P.ch - P.rh * ql) * zl := by
      apply max_eq_left
      nlinarith
    have hmaxF : max (P.cl * zl - P.ch * zl)
        ((P.cl - P.rl * ql) * yl + P.rl * ql * zl - P.ch * yl) = P.cl * zl - P.ch * zl := by
      apply max_eq_left
      have h1 : 0 ≤ (P.ch - P.cl) * (yl - zl) :=
        mul_nonneg (by linarith [hP.cost_lt]) (sub_nonneg.2 hzy)
      have h2 : 0 ≤ P.rl * ql * (yl - zl) := mul_nonneg hrlq (sub_nonneg.2 hzy)
      nlinarith
    rw [hmaxT, hmaxF]
    ring
  exact ⟨hic, hU, hdev⟩

end Proposition1Proof

open Proposition1Proof in
theorem solution (P : Params) (hP : P.Standing) (hSO : P.SecondOrder)
    (hFB : P.FirstBestAdmissible) {q y z : ℝ} (hC : P.Candidate q y z) :
    P.IsOptimal (P.contractStar q y z) ∧
    P.U (P.contractStar q y z) .h = 0 ∧
    P.U (P.contractStar q y z) .l = P.rent q y z ∧
    0 < P.rent q y z ∧
    (∀ φ, P.IsOptimal φ →
      (∀ θ, (φ θ).q₁ = (P.contractStar q y z θ).q₁ ∧
        ∀ Λ, (φ θ).q₂ Λ = (P.contractStar q y z θ).q₂ Λ) ∧
      P.U φ .h = 0 ∧ P.U φ .l = P.rent q y z) ∧
    (P.rh * q ≠ P.ch - P.cl →
      q = (P.a₁ - P.ch) / 2 + P.δ / 2 * (P.ρ * P.rh * y) -
        1 / 2 * P.kappa * P.marginalRent q y z) ∧
    (P.Feasible (P.printedContract q y z) ↔ P.PrintedRentCondition q y z) ∧
    (P.PrintedRentCondition q y z → P.IsOptimal (P.printedContract q y z)) := by
  have ⟨hzy, hy_p, hz_p⟩ := candidate_zy_and_periodTwo hC
  have hrent_pos : 0 < P.rent q y z := rent_pos hP hC
  have hzy_l : P.firstBestTwo .l false ≤ P.firstBestTwo .l true := firstBestTwo_le P hP hSO hFB
  have hdef := SupplierLearning.deferred_payment P hP hC.q_nonneg hzy hC.capacity
    (φ := P.contractStar q y z) rfl
  have ⟨hic_l, hU_l⟩ := correctedLowTerm_props P hP hSO hFB (P.rent q y z)
    (φ := P.contractStar q y z) rfl
  have himpl := (SupplierLearning.implementability P hP hSO hFB hC).1
  have hic_star : ∀ θ Λ Λ',
      P.stagePayoff θ Λ (P.contractStar q y z θ) Λ' ≤
        P.stagePayoff θ Λ (P.contractStar q y z θ) Λ := by
    intro θ Λ Λ'
    cases θ with
    | l => exact hic_l Λ Λ'
    | h =>
      cases Λ <;> cases Λ'
      · exact le_rfl
      · exact hdef.2.2.1
      · exact hdef.2.1
      · exact le_rfl
  have hfeas_star : P.Feasible (P.contractStar q y z) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hic_star⟩
    · intro θ; cases θ
      · exact hFB.q₁_nonneg
      · exact hC.q_nonneg
    · intro θ Λ; cases θ <;> cases Λ
      · exact hFB.q₂_nonneg
      · exact le_trans hFB.q₂_nonneg hzy_l
      · exact hC.z_nonneg
      · exact le_trans hC.z_nonneg hzy
    · intro θ; cases θ
      · exact hFB.capacity
      · exact hC.capacity
    · intro θ; cases θ
      · rw [hU_l]; exact le_of_lt hrent_pos
      · rw [hdef.1]
    · intro θ θ'; cases θ <;> cases θ'
      · exact le_rfl
      · rw [hdef.2.2.2, hU_l]
      · rw [hdef.1]; exact himpl
      · exact le_rfl
  -- Exact buyer payoff of contractStar
  have hV_star : P.buyerPayoff (P.contractStar q y z) =
      P.ν * P.typeSurplus .l (P.firstBestOne .l) (P.firstBestTwo .l true) (P.firstBestTwo .l false) +
        (1 - P.ν) * P.reducedValue q := by
    rw [buyerPayoff_eq_of_ic hic_star, hU_l, hdef.1]
    have hq_l : (P.contractStar q y z .l).q₁ = P.firstBestOne .l := rfl
    have hy_l : (P.contractStar q y z .l).q₂ true = P.firstBestTwo .l true := rfl
    have hz_l : (P.contractStar q y z .l).q₂ false = P.firstBestTwo .l false := rfl
    have hq_h : (P.contractStar q y z .h).q₁ = q := rfl
    have hy_h : (P.contractStar q y z .h).q₂ true = y := rfl
    have hz_h : (P.contractStar q y z .h).q₂ false = z := rfl
    rw [hq_l, hy_l, hz_l, hq_h, hy_h, hz_h]
    have hF_eq : P.reducedValue q = P.typeSurplus .h q y z - P.kappa * P.rent q y z := by
      unfold Params.reducedValue Params.reducedObjective
      rw [← hy_p, ← hz_p, rent_eq_rentBound hzy]
    rw [hF_eq]
    unfold Params.kappa
    have h1ν : 1 - P.ν ≠ 0 := ne_of_gt (one_sub_nu_pos hP)
    field_simp [h1ν]
    ring
  -- Master upper bound for any feasible contract φ
  have hopt_l := (SupplierLearning.lemma_1_b P hP .l hSO.learning).1
  have hkink := ((SupplierLearning.kink_and_position P hP hSO).2.2.2.2 q y z hC).1
  have hbound : ∀ φ, P.Feasible φ →
      P.buyerPayoff φ ≤ P.buyerPayoff (P.contractStar q y z) := by
    intro φ hφ
    have hlow := (SupplierLearning.lowest_rent P hP hφ).2.2
    have h1 : P.typeSurplus .l (φ .l).q₁ ((φ .l).q₂ true) ((φ .l).q₂ false) ≤
        P.typeSurplus .l (P.firstBestOne .l) (P.firstBestTwo .l true) (P.firstBestTwo .l false) :=
      (hopt_l _ _ _).1
    have h2 : P.reducedObjective (φ .h).q₁ ((φ .h).q₂ true) ((φ .h).q₂ false) ≤
        P.reducedValue (φ .h).q₁ := (feasible_reducedObjective_le P hP hφ).1
    have h3 : P.reducedValue (φ .h).q₁ ≤ P.reducedValue q :=
      (hkink (φ .h).q₁ ⟨hφ.q₁_nonneg .h, hφ.capacity .h⟩).1
    have hU_h : 0 ≤ P.U φ .h := hφ.ir .h
    have hrw : P.ν * (P.typeSurplus .l (φ .l).q₁ ((φ .l).q₂ true) ((φ .l).q₂ false) -
          P.rentBound (φ .h).q₁ ((φ .h).q₂ true) ((φ .h).q₂ false)) +
        (1 - P.ν) * P.typeSurplus .h (φ .h).q₁ ((φ .h).q₂ true) ((φ .h).q₂ false) =
        P.ν * P.typeSurplus .l (φ .l).q₁ ((φ .l).q₂ true) ((φ .l).q₂ false) +
        (1 - P.ν) * P.reducedObjective (φ .h).q₁ ((φ .h).q₂ true) ((φ .h).q₂ false) := by
      unfold Params.reducedObjective Params.kappa
      have h1ν : 1 - P.ν ≠ 0 := ne_of_gt (one_sub_nu_pos hP)
      field_simp [h1ν]; ring
    rw [hV_star]
    have hν : 0 < P.ν := hP.ν_pos
    have h1ν : 0 < 1 - P.ν := one_sub_nu_pos hP
    nlinarith
  have hisOpt_star : P.IsOptimal (P.contractStar q y z) := ⟨hfeas_star, hbound⟩
  -- Uniqueness of optimal quantities and rents
  have huniq : ∀ φ, P.IsOptimal φ →
      (∀ θ, (φ θ).q₁ = (P.contractStar q y z θ).q₁ ∧
        ∀ Λ, (φ θ).q₂ Λ = (P.contractStar q y z θ).q₂ Λ) ∧
      P.U φ .h = 0 ∧ P.U φ .l = P.rent q y z := by
    intro φ hφOpt
    have hφ := hφOpt.1
    have hV_eq : P.buyerPayoff φ = P.buyerPayoff (P.contractStar q y z) :=
      le_antisymm (hbound φ hφ) (hφOpt.2 _ hfeas_star)
    have hlow := (SupplierLearning.lowest_rent P hP hφ).2.2
    have h1 := hopt_l (φ .l).q₁ ((φ .l).q₂ true) ((φ .l).q₂ false)
    have h2 := feasible_reducedObjective_le P hP hφ
    have h3 := hkink (φ .h).q₁ ⟨hφ.q₁_nonneg .h, hφ.capacity .h⟩
    have hU_h_nonneg : 0 ≤ P.U φ .h := hφ.ir .h
    have hrw : P.ν * (P.typeSurplus .l (φ .l).q₁ ((φ .l).q₂ true) ((φ .l).q₂ false) -
          P.rentBound (φ .h).q₁ ((φ .h).q₂ true) ((φ .h).q₂ false)) +
        (1 - P.ν) * P.typeSurplus .h (φ .h).q₁ ((φ .h).q₂ true) ((φ .h).q₂ false) =
        P.ν * P.typeSurplus .l (φ .l).q₁ ((φ .l).q₂ true) ((φ .l).q₂ false) +
        (1 - P.ν) * P.reducedObjective (φ .h).q₁ ((φ .h).q₂ true) ((φ .h).q₂ false) := by
      unfold Params.reducedObjective Params.kappa
      have h1ν : 1 - P.ν ≠ 0 := ne_of_gt (one_sub_nu_pos hP)
      field_simp [h1ν]; ring
    rw [hV_star] at hV_eq
    have hν : 0 < P.ν := hP.ν_pos
    have h1ν : 0 < 1 - P.ν := one_sub_nu_pos hP
    have hW_l_eq : P.typeSurplus .l (φ .l).q₁ ((φ .l).q₂ true) ((φ .l).q₂ false) =
        P.typeSurplus .l (P.firstBestOne .l) (P.firstBestTwo .l true) (P.firstBestTwo .l false) := by
      nlinarith [h1.1, h2.1, h3.1]
    have hH_eq : P.reducedObjective (φ .h).q₁ ((φ .h).q₂ true) ((φ .h).q₂ false) =
        P.reducedValue (φ .h).q₁ := by
      nlinarith [h1.1, h2.1, h3.1]
    have hF_eq : P.reducedValue (φ .h).q₁ = P.reducedValue q := by
      nlinarith [h1.1, h2.1, h3.1]
    have hUh_eq : P.U φ .h = 0 := by
      nlinarith [h1.1, h2.1, h3.1]
    have ⟨hql_eq, hyl_eq, hzl_eq⟩ := h1.2 hW_l_eq
    have hqh_eq : (φ .h).q₁ = q := h3.2 hF_eq
    have ⟨hyh_eq, hzh_eq⟩ := h2.2 hH_eq
    rw [hqh_eq, ← hy_p] at hyh_eq
    rw [hqh_eq, ← hz_p] at hzh_eq
    have hUl_eq : P.U φ .l = P.rent q y z := by
      have hV_φ := buyerPayoff_eq_of_ic hφ.ic_outcome
      rw [hql_eq, hyl_eq, hzl_eq, hqh_eq, hyh_eq, hzh_eq, hUh_eq] at hV_φ
      have hF_q : P.reducedValue q = P.typeSurplus .h q y z - P.kappa * P.rent q y z := by
        unfold Params.reducedValue Params.reducedObjective
        rw [← hy_p, ← hz_p, rent_eq_rentBound hzy]
      rw [hF_q] at hV_eq
      have hκ : (1 - P.ν) * P.kappa = P.ν := by
        unfold Params.kappa; field_simp [ne_of_gt h1ν]
      have hν_eq : P.ν * P.U φ .l = P.ν * P.rent q y z := by
        linear_combination hV_φ - hV_eq + P.rent q y z * hκ
      exact mul_left_cancel₀ (ne_of_gt hν) hν_eq
    refine ⟨fun θ => ?_, hUh_eq, hUl_eq⟩
    cases θ with
    | l =>
      refine ⟨hql_eq, fun Λ => ?_⟩
      cases Λ
      · exact hzl_eq
      · exact hyl_eq
    | h =>
      refine ⟨hqh_eq, fun Λ => ?_⟩
      cases Λ
      · exact hzh_eq
      · exact hyh_eq
  -- First-order form away from kink
  have hfoc : P.rh * q ≠ P.ch - P.cl →
      q = (P.a₁ - P.ch) / 2 + P.δ / 2 * (P.ρ * P.rh * y) -
        1 / 2 * P.kappa * P.marginalRent q y z := by
    intro hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hslope := hC.slope_below hlt
      unfold Params.slopeRight Params.slopeGap at hslope
      unfold Params.marginalRent
      have hnk : ¬ (P.ch - P.rh * q ≤ P.cl) := by linarith
      simp only [if_neg hnk]
      linarith
    · have hslope := hC.slope_above hgt
      unfold Params.slopeRight at hslope
      unfold Params.marginalRent
      have hk : P.ch - P.rh * q ≤ P.cl := by linarith
      simp only [if_pos hk]
      linarith
  -- Printed contract feasibility and optimality
  have hdef_pr := SupplierLearning.deferred_payment P hP hC.q_nonneg hzy hC.capacity
    (φ := P.printedContract q y z) rfl
  have ⟨hic_l_pr, hU_l_pr, hdev_pr⟩ := printedLowTerm_props P hP hSO hFB (P.rent q y z)
    (φ := P.printedContract q y z) rfl
  have hic_pr : ∀ θ Λ Λ',
      P.stagePayoff θ Λ (P.printedContract q y z θ) Λ' ≤
        P.stagePayoff θ Λ (P.printedContract q y z θ) Λ := by
    intro θ Λ Λ'
    cases θ with
    | l => exact hic_l_pr Λ Λ'
    | h =>
      cases Λ <;> cases Λ'
      · exact le_rfl
      · exact hdef_pr.2.2.1
      · exact hdef_pr.2.1
      · exact le_rfl
  have hfeas_pr_iff : P.Feasible (P.printedContract q y z) ↔ P.PrintedRentCondition q y z := by
    constructor
    · intro hfeas
      have hich : P.supplierPayoff (P.printedContract q y z) .h .l ≤
          P.U (P.printedContract q y z) .h := hfeas.ic_type .h .l
      rw [hdef_pr.1, hdev_pr] at hich
      unfold Params.PrintedRentCondition
      linarith
    · intro hPR
      refine ⟨?_, ?_, ?_, ?_, ?_, hic_pr⟩
      · intro θ; cases θ
        · exact hFB.q₁_nonneg
        · exact hC.q_nonneg
      · intro θ Λ; cases θ <;> cases Λ
        · exact hFB.q₂_nonneg
        · exact le_trans hFB.q₂_nonneg hzy_l
        · exact hC.z_nonneg
        · exact le_trans hC.z_nonneg hzy
      · intro θ; cases θ
        · exact hFB.capacity
        · exact hC.capacity
      · intro θ; cases θ
        · rw [hU_l_pr]; exact le_of_lt hrent_pos
        · rw [hdef_pr.1]
      · intro θ θ'; cases θ <;> cases θ'
        · exact le_rfl
        · rw [hdef_pr.2.2.2, hU_l_pr]
        · rw [hdef_pr.1, hdev_pr]
          unfold Params.PrintedRentCondition at hPR
          linarith
        · exact le_rfl
  have hopt_pr : P.PrintedRentCondition q y z → P.IsOptimal (P.printedContract q y z) := by
    intro hPR
    refine ⟨hfeas_pr_iff.2 hPR, fun φ hφ => ?_⟩
    have hV_eq : P.buyerPayoff (P.printedContract q y z) = P.buyerPayoff (P.contractStar q y z) := by
      rw [buyerPayoff_eq_of_ic hic_pr, buyerPayoff_eq_of_ic hic_star,
        hU_l_pr, hU_l, hdef_pr.1, hdef.1]
      rfl
    rw [hV_eq]
    exact hbound φ hφ
  exact ⟨hisOpt_star, hdef.1, hU_l, hrent_pos, huniq, hfoc, hfeas_pr_iff, hopt_pr⟩
