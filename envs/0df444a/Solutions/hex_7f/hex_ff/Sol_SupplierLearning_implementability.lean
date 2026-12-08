-- Prove2me | solution 1 for SupplierLearning.implementability
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T19:37:02.022479+00:00
-- url     : https://prove2.me/submissions/eb590e2e-c72a-4bb6-99c7-a344b5000e76

import Definitions.hex_a4.hex_1e.Def_SupplierLearning_Params
import Definitions.hex_db.hex_52.Def_SupplierLearning_Params_Standing
import Definitions.hex_dd.hex_85.Def_SupplierLearning_Params_deltaC
import Definitions.hex_27.hex_50.Def_SupplierLearning_Params_supplierPayoff
import Definitions.hex_93.hex_c3.Def_SupplierLearning_Params_firstBestOne
import Definitions.hex_a2.hex_c9.Def_SupplierLearning_Params_firstBestTwo
import Definitions.hex_2e.hex_20.Def_SupplierLearning_Params_rent
import Definitions.hex_72.hex_04.Def_SupplierLearning_Params_Candidate
import Definitions.hex_3a.hex_f6.Def_SupplierLearning_Params_SecondOrder
import Definitions.hex_3e.hex_c2.Def_SupplierLearning_Params_FirstBestAdmissible
import Definitions.hex_0f.hex_a9.Def_SupplierLearning_Params_contractStar
import Definitions.hex_87.hex_47.Def_SupplierLearning_Params_rentFloor
import Theorems.hex_c9.hex_33.Thm_SupplierLearning_lemma_1_b
import Theorems.hex_c9.hex_56.Thm_SupplierLearning_period_two_single
import Theorems.hex_2c.hex_96.Thm_SupplierLearning_period_two_double
import Theorems.hex_d6.hex_97.Thm_SupplierLearning_kink_and_position

open SupplierLearning

namespace ImplementabilityProof

private lemma one_sub_nu_pos {P : Params} (hP : P.Standing) : 0 < 1 - P.ν := by
  linarith [hP.ν_lt_one]

private lemma one_sub_rho_pos {P : Params} (hP : P.Standing) : 0 < 1 - P.ρ := by
  linarith [hP.ρ_lt_one]

private lemma kappa_pos {P : Params} (hP : P.Standing) : 0 < P.kappa :=
  div_pos hP.ν_pos (one_sub_nu_pos hP)

private lemma deltaC_pos {P : Params} (hP : P.Standing) : 0 < P.deltaC := by
  unfold Params.deltaC; linarith [hP.cost_lt]

private lemma firstBestTwo_false_eq (P : Params) :
    P.firstBestTwo .l false = (P.a₂ - P.cl) / 2 := by
  unfold Params.firstBestTwo Params.cost Params.rate outcomeValue
  ring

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

private lemma firstBestTwo_true_foc (P : Params) (hSO : P.SecondOrder) :
    P.a₂ - P.cl + P.rl * P.firstBestOne .l = 2 * P.firstBestTwo .l true := by
  have h1 := firstBestTwo_sub_eq P hSO
  have h2 := firstBestTwo_false_eq P
  linarith

private lemma firstBestTwo_le (P : Params) (hP : P.Standing) (hSO : P.SecondOrder)
    (hFB : P.FirstBestAdmissible) :
    P.firstBestTwo .l false ≤ P.firstBestTwo .l true := by
  have h := firstBestTwo_sub_eq P hSO
  have hpos : 0 ≤ P.rl / 2 * P.firstBestOne .l :=
    mul_nonneg (div_nonneg (le_of_lt hP.rl_pos) (by norm_num)) hFB.q₁_nonneg
  linarith

private lemma typeSurplus_sub_eq_rentFloor (P : Params) (q y z : ℝ) :
    P.typeSurplus .l q y z - P.typeSurplus .h q y z = P.rentFloor q y z := by
  unfold Params.typeSurplus Params.rentFloor Params.cost Params.rate Params.deltaC Params.deltaR
  ring

private lemma rent_eq_rentBound {P : Params} {q y z : ℝ} (hzy : z ≤ y) :
    P.rent q y z = P.rentBound q y z := by
  unfold Params.rent Params.rentBound Params.rentFloor Params.deltaC Params.deltaR
  by_cases hk : P.ch - P.rh * q ≤ P.cl
  · simp only [if_pos hk]
    have hle : (P.ch - P.cl - P.rh * q) * (y - z) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.2 hzy)
    rw [max_eq_left hle]
    ring
  · simp only [if_neg hk]
    have hge : 0 ≤ (P.ch - P.cl - P.rh * q) * (y - z) :=
      mul_nonneg (by linarith) (sub_nonneg.2 hzy)
    rw [max_eq_right hge]
    ring

private lemma supplierPayoff_h_l_eq (P : Params) (hP : P.Standing) (hSO : P.SecondOrder)
    (hFB : P.FirstBestAdmissible) (q y z : ℝ) :
    P.supplierPayoff (P.contractStar q y z) .h .l =
      P.rent q y z -
        (P.rentFloor (P.firstBestOne .l) (P.firstBestTwo .l true) (P.firstBestTwo .l false) -
          P.δ * P.ρ * max 0 ((P.deltaC - P.rh * P.firstBestOne .l) *
            (P.firstBestTwo .l true - P.firstBestTwo .l false))) := by
  set ql := P.firstBestOne .l
  set yl := P.firstBestTwo .l true
  set zl := P.firstBestTwo .l false
  have hzy : zl ≤ yl := firstBestTwo_le P hP hSO hFB
  have hΔ : 0 < P.ch - P.cl := by linarith [hP.cost_lt]
  unfold Params.supplierPayoff Params.contractStar Params.correctedLowTerm
    Params.expectOutcome Params.stagePayoff Params.learnedCost Params.cost Params.rate outcomeValue
    Params.rentFloor Params.deltaC Params.deltaR
  simp only [mul_one, mul_zero, sub_zero]
  have hmaxF : max (P.cl * zl - P.ch * zl)
      ((P.cl - P.rl * ql) * yl + P.rl * ql * yl - P.ch * yl) = P.cl * zl - P.ch * zl := by
    apply max_eq_left
    nlinarith
  rw [hmaxF]
  have hmaxT : max (P.cl * zl - (P.ch - P.rh * ql) * zl)
      ((P.cl - P.rl * ql) * yl + P.rl * ql * yl - (P.ch - P.rh * ql) * yl) =
      ((P.cl - P.ch + P.rh * ql) * yl) + max 0 ((P.ch - P.cl - P.rh * ql) * (yl - zl)) := by
    rcases le_or_gt ((P.ch - P.cl - P.rh * ql) * (yl - zl)) 0 with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right (le_of_lt h), max_eq_left (by linarith)]; ring
  rw [hmaxT]
  ring

private lemma reducedObjective_le_of_candidate (P : Params) (hP : P.Standing) (hSO : P.SecondOrder)
    {q y z : ℝ} (hC : P.Candidate q y z) {q' y' z' : ℝ}
    (hq' : q' ∈ P.capacityDomain) (hzy' : z' ≤ y') :
    P.reducedObjective q' y' z' ≤ P.reducedObjective q y z := by
  have hp : y = P.periodTwoHigh q ∧ z = P.periodTwoLow q := by
    unfold Params.periodTwoHigh Params.periodTwoLow
    rcases hC.period_two with ⟨hlt, rfl, rfl⟩ | ⟨hle, rfl, rfl⟩
    · simp [hlt]
    · simp [not_lt.2 hle]
  have hF_eq : P.reducedObjective q y z = P.reducedValue q := by
    unfold Params.reducedValue; rw [hp.1, hp.2]
  rw [hF_eq]
  have hstep1 : P.reducedObjective q' y' z' ≤ P.reducedValue q' := by
    unfold Params.reducedValue Params.periodTwoHigh Params.periodTwoLow
    by_cases hk : P.ch - P.rh * q' ≤ P.cl
    · have ⟨h1, h2, _⟩ := SupplierLearning.period_two_single P hP hk
      split_ifs with hsep
      · exact ((h1 hsep).2 y' z' hzy').1
      · exact ((h2 (not_lt.1 hsep)).2 y' z' hzy').1
    · push Not at hk
      have ⟨h1, h2, _⟩ := SupplierLearning.period_two_double P hP hq'.1 hk
      split_ifs with hsep
      · exact ((h1 hsep).2 y' z' hzy').1
      · exact ((h2 (not_lt.1 hsep)).2 y' z' hzy').1
  have hstep2 : P.reducedValue q' ≤ P.reducedValue q :=
    (((SupplierLearning.kink_and_position P hP hSO).2.2.2.2 q y z hC).1 q' hq').1
  exact le_trans hstep1 hstep2

private lemma typeSurplus_h_add_rentBound_le (P : Params) (hP : P.Standing) (hSO : P.SecondOrder)
    {q y z : ℝ} (hC : P.Candidate q y z) :
    P.typeSurplus .h q y z + P.rentBound q y z ≤
      P.typeSurplus .l (P.firstBestOne .l) (P.firstBestTwo .l true) (P.firstBestTwo .l false) := by
  have hopt_l := (SupplierLearning.lemma_1_b P hP .l hSO.learning).1
  by_cases hcase : P.ch - P.rh * q ≤ P.cl ∨ y = z
  · have hmax : max (0 : ℝ) ((P.deltaC - P.rh * q) * (y - z)) = 0 := by
      rcases hcase with hk | rfl
      · have hzy : z ≤ y := by
          rcases hC.period_two with ⟨hlt, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
          · exact le_of_lt hlt
          · exact le_rfl
        apply max_eq_left
        exact mul_nonpos_of_nonpos_of_nonneg (by unfold Params.deltaC; linarith) (sub_nonneg.2 hzy)
      · simp
    have hrb : P.rentBound q y z = P.rentFloor q y z := by
      unfold Params.rentBound; rw [hmax]; ring
    rw [hrb, ← typeSurplus_sub_eq_rentFloor]
    linarith [(hopt_l q y z).1]
  · push Not at hcase
    obtain ⟨hk_lt, hyz_ne⟩ := hcase
    have hsep : P.separatingLow q < P.separatingHigh q ∧
        y = P.separatingHigh q ∧ z = P.separatingLow q := by
      rcases hC.period_two with h | ⟨_, rfl, rfl⟩
      · exact h
      · exact absurd rfl hyz_ne
    have hnk : ¬ (P.ch - P.rh * q ≤ P.cl) := not_le.2 hk_lt
    have hy_eq : y = (P.a₂ - P.ch + P.rh * q) / 2 +
        1 / 2 * P.kappa * ((P.rh - P.ρ * P.rl) / P.ρ) * q -
        1 / 2 * P.kappa * (1 / P.ρ) * P.deltaC := by
      rw [hsep.2.1]; unfold Params.separatingHigh; simp [hnk]
    have hz_eq : z = (P.a₂ - P.ch) / 2 - 1 / 2 * P.kappa * P.rh * q := by
      rw [hsep.2.2]; unfold Params.separatingLow; simp [hnk]
    set zl := P.firstBestTwo .l false
    have hzl_eq : zl = (P.a₂ - P.cl) / 2 := firstBestTwo_false_eq P
    have hzy : z ≤ y := by rw [hsep.2.1, hsep.2.2]; exact le_of_lt hsep.1
    have hmax : max (0 : ℝ) ((P.deltaC - P.rh * q) * (y - z)) =
        (P.deltaC - P.rh * q) * (y - z) := by
      apply max_eq_right
      exact mul_nonneg (by unfold Params.deltaC; linarith) (sub_nonneg.2 hzy)
    have hdiff_surplus : P.typeSurplus .l q y zl - (P.typeSurplus .h q y z + P.rentBound q y z) =
        P.δ * (1 - P.ρ) * ((zl - z) ^ 2 - (P.deltaC - P.rh * q) * (y - z)) := by
      unfold Params.rentBound
      rw [hmax]
      unfold Params.typeSurplus Params.rentFloor Params.cost Params.rate Params.deltaC Params.deltaR
      rw [hzl_eq]
      ring
    -- Key algebraic bound: 2 * (y - z) ≤ (1 + κ) * rh * q
    have hyz_bound : 2 * (y - z) ≤ (1 + P.kappa) * P.rh * q := by
      have hρ : P.ρ ≠ 0 := ne_of_gt hP.ρ_pos
      have h1ν : 1 - P.ν ≠ 0 := ne_of_gt (one_sub_nu_pos hP)
      have hid : 2 * (y - z) =
          (P.rh - P.ν * P.rl) / (1 - P.ν) * q - P.kappa / P.ρ * (P.deltaC - P.rh * q) := by
        rw [hy_eq, hz_eq]; unfold Params.kappa
        field_simp [hρ, h1ν]; ring
      have h1 : 0 ≤ P.kappa / P.ρ * (P.deltaC - P.rh * q) :=
        mul_nonneg (div_nonneg (le_of_lt (kappa_pos hP)) (le_of_lt hP.ρ_pos))
          (by unfold Params.deltaC; linarith)
      have h2 : (P.rh - P.ν * P.rl) / (1 - P.ν) ≤ (1 + P.kappa) * P.rh := by
        have hEq : (1 + P.kappa) * P.rh - (P.rh - P.ν * P.rl) / (1 - P.ν) =
            P.ν * P.rl / (1 - P.ν) := by
          unfold Params.kappa; field_simp [h1ν]; ring
        have hpos : 0 < P.ν * P.rl / (1 - P.ν) :=
          div_pos (mul_pos hP.ν_pos hP.rl_pos) (one_sub_nu_pos hP)
        linarith
      have h3 : (P.rh - P.ν * P.rl) / (1 - P.ν) * q ≤ (1 + P.kappa) * P.rh * q :=
        mul_le_mul_of_nonneg_right h2 hC.q_nonneg
      linarith
    have hzlz : 2 * (zl - z) = P.deltaC + P.kappa * P.rh * q := by
      rw [hzl_eq, hz_eq]; unfold Params.deltaC; ring
    have hΔsub : 0 ≤ P.deltaC - P.rh * q := by unfold Params.deltaC; linarith
    have hbracket : 0 ≤ (zl - z) ^ 2 - (P.deltaC - P.rh * q) * (y - z) := by
      have hstep : 2 * (P.deltaC - P.rh * q) * (2 * (y - z)) ≤
          2 * (P.deltaC - P.rh * q) * ((1 + P.kappa) * P.rh * q) :=
        mul_le_mul_of_nonneg_left hyz_bound (by linarith)
      have hsos : (P.deltaC + P.kappa * P.rh * q) ^ 2 -
          2 * (P.deltaC - P.rh * q) * ((1 + P.kappa) * P.rh * q) =
          (P.deltaC - P.rh * q) ^ 2 + ((1 + P.kappa) * (P.rh * q)) ^ 2 := by ring
      have hnonneg : 0 ≤ (P.deltaC - P.rh * q) ^ 2 + ((1 + P.kappa) * (P.rh * q)) ^ 2 := by
        positivity
      nlinarith
    have hge0 : 0 ≤ P.typeSurplus .l q y zl - (P.typeSurplus .h q y z + P.rentBound q y z) := by
      rw [hdiff_surplus]
      exact mul_nonneg (mul_nonneg (le_of_lt hP.δ_pos) (le_of_lt (one_sub_rho_pos hP))) hbracket
    linarith [(hopt_l q y zl).1]

end ImplementabilityProof

open ImplementabilityProof in
theorem solution (P : Params) (hP : P.Standing) (hSO : P.SecondOrder)
    (hFB : P.FirstBestAdmissible) {q y z : ℝ} (hC : P.Candidate q y z) :
    P.supplierPayoff (P.contractStar q y z) .h .l ≤ 0 ∧
    P.rent q y z ≤
      P.rentFloor (P.firstBestOne .l) (P.firstBestTwo .l true) (P.firstBestTwo .l false) -
        P.δ * P.ρ * max 0 ((P.deltaC - P.rh * P.firstBestOne .l) *
          (P.firstBestTwo .l true - P.firstBestTwo .l false)) := by
  set ql := P.firstBestOne .l
  set yl := P.firstBestTwo .l true
  set zl := P.firstBestTwo .l false
  have hzy : z ≤ y := by
    rcases hC.period_two with ⟨hlt, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact le_of_lt hlt
    · exact le_rfl
  have hzy_l : zl ≤ yl := firstBestTwo_le P hP hSO hFB
  have hql_mem : ql ∈ P.capacityDomain := ⟨hFB.q₁_nonneg, hFB.capacity⟩
  have hrb_eq : P.rent q y z = P.rentBound q y z := rent_eq_rentBound hzy
  have hκ : 0 < P.kappa := kappa_pos hP
  have h1κ : 0 < 1 + P.kappa := by linarith
  have hW_bound := typeSurplus_h_add_rentBound_le P hP hSO hC
  have hmain : P.rent q y z ≤
      P.rentFloor ql yl zl - P.δ * P.ρ * max 0 ((P.deltaC - P.rh * ql) * (yl - zl)) := by
    rw [hrb_eq]
    by_cases hcase : P.deltaC - P.rh * ql ≤ 0
    · have hmax : max (0 : ℝ) ((P.deltaC - P.rh * ql) * (yl - zl)) = 0 :=
        max_eq_left (mul_nonpos_of_nonpos_of_nonneg hcase (sub_nonneg.2 hzy_l))
      rw [hmax, mul_zero, sub_zero]
      have hH := reducedObjective_le_of_candidate P hP hSO hC hql_mem hzy_l
      unfold Params.reducedObjective at hH
      have hrb_l : P.rentBound ql yl zl = P.rentFloor ql yl zl := by
        unfold Params.rentBound; rw [hmax]; ring
      rw [hrb_l] at hH
      have hdiff := typeSurplus_sub_eq_rentFloor P ql yl zl
      nlinarith
    · push Not at hcase
      have hmax : max (0 : ℝ) ((P.deltaC - P.rh * ql) * (yl - zl)) =
          (P.deltaC - P.rh * ql) * (yl - zl) :=
        max_eq_right (mul_nonneg (le_of_lt hcase) (sub_nonneg.2 hzy_l))
      rw [hmax]
      have hH := reducedObjective_le_of_candidate P hP hSO hC hql_mem (le_refl zl)
      unfold Params.reducedObjective at hH
      have hrb_0 : P.rentBound ql zl zl = P.rentFloor ql zl zl := by
        unfold Params.rentBound; simp
      rw [hrb_0] at hH
      have hdiff0 := typeSurplus_sub_eq_rentFloor P ql zl zl
      have hWl_diff : P.typeSurplus .l ql yl zl - P.typeSurplus .l ql zl zl =
          P.δ * P.ρ * (yl - zl) ^ 2 := by
        unfold Params.typeSurplus Params.cost Params.rate
        dsimp only
        have hfoc := firstBestTwo_true_foc P hSO
        change P.a₂ - P.cl + P.rl * ql = 2 * yl at hfoc
        linear_combination P.δ * P.ρ * (yl - zl) * hfoc
      have hrf_diff : P.rentFloor ql yl zl - P.δ * P.ρ * ((P.deltaC - P.rh * ql) * (yl - zl)) =
          P.rentFloor ql zl zl + P.δ * P.ρ * P.rl * ql * (yl - zl) := by
        unfold Params.rentFloor Params.deltaR
        ring
      rw [hrf_diff]
      have hyl_sub := firstBestTwo_sub_eq P hSO
      have hsq_le : (yl - zl) ^ 2 ≤ (1 + P.kappa) * (P.rl * ql * (yl - zl)) := by
        have h1 : (yl - zl) ^ 2 = 1 / 2 * (P.rl * ql * (yl - zl)) := by nlinarith
        have hnonneg : 0 ≤ P.rl * ql * (yl - zl) :=
          mul_nonneg (mul_nonneg (le_of_lt hP.rl_pos) hFB.q₁_nonneg) (sub_nonneg.2 hzy_l)
        nlinarith
      have hδρ : 0 < P.δ * P.ρ := mul_pos hP.δ_pos hP.ρ_pos
      have hmul : P.δ * P.ρ * (yl - zl) ^ 2 ≤
          (1 + P.kappa) * (P.δ * P.ρ * P.rl * ql * (yl - zl)) := by nlinarith
      nlinarith
  refine ⟨?_, hmain⟩
  rw [supplierPayoff_h_l_eq P hP hSO hFB q y z]
  linarith
