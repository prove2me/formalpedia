-- Prove2me | solution 1 for WangRenyiEntropy.Noninteger.poisson_word_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:11:06.256259+00:00
-- url     : https://prove2.me/submissions/989792c3-ec7d-4c0b-9db3-5f16f58d6fd9

import Theorems.hex_a2.hex_bf.Thm_WangRenyiEntropy_Noninteger_two_prior_lower_bound
import Theorems.hex_57.hex_46.Thm_WangRenyiEntropy_Noninteger_hard_instance_concentration
import Theorems.hex_23.hex_57.Thm_WangRenyiEntropy_Noninteger_hard_instance_tv
import Theorems.hex_e9.hex_78.Thm_WangRenyiEntropy_Noninteger_hard_instance_parameters
import Theorems.hex_47.hex_aa.Thm_WangRenyiEntropy_Noninteger_constructive_moment_matching
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open WangRenyiEntropy.Noninteger
lemma lb_hardVec_isLaw (d m s : ℕ) (t : ℝ) (U : Fin m → ℝ) (hd : 1 ≤ d) (hs : 1 ≤ s)
    (hms : m + s ≤ d) (ht : 0 < t) :
    QAlgorithms.Papers.Independent.Information100.P56.IsLaw (hardVec d m s t U) := by
  by_cases hc : (∀ j, 0 ≤ U j) ∧ 1 / 2 ≤ hardRemainder t U
  · have hsR : (0 : ℝ) < s := by exact_mod_cast hs
    have key : ∀ i : Fin d, hardVec d m s t U i =
        (if h : (i : ℕ) < m then t * U ⟨i, h⟩ else 0) +
        (if m ≤ (i : ℕ) ∧ (i : ℕ) < m + s then hardRemainder t U / s else 0) := by
      intro i
      unfold hardVec
      rw [if_pos hc]
      by_cases h1 : (i : ℕ) < m
      · rw [dif_pos h1, dif_pos h1, if_neg (by omega)]; ring
      · rw [dif_neg h1, dif_neg h1]
        by_cases h2 : (i : ℕ) < m + s
        · rw [if_pos h2, if_pos ⟨by omega, h2⟩]; ring
        · rw [if_neg h2, if_neg (by omega)]; ring
    refine ⟨fun i => ?_, ?_⟩
    · rw [key]
      apply add_nonneg
      · split_ifs with h
        · exact mul_nonneg ht.le (hc.1 _)
        · exact le_rfl
      · split_ifs
        · exact div_nonneg (by linarith [hc.2]) hsR.le
        · exact le_rfl
    · simp_rw [key]
      rw [Finset.sum_add_distrib]
      have e1 : ∑ i : Fin d, (if h : (i : ℕ) < m then t * U ⟨i, h⟩ else 0) = t * ∑ j, U j := by
        rw [Fin.sum_univ_eq_sum_range (fun n => if h : n < m then t * U ⟨n, h⟩ else 0) d]
        rw [← Finset.sum_subset (Finset.range_mono (by omega : m ≤ d))]
        · rw [← Fin.sum_univ_eq_sum_range (fun n => if h : n < m then t * U ⟨n, h⟩ else 0) m,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [dif_pos j.isLt]
        · intro x _ hx
          simp only [Finset.mem_range] at hx
          rw [dif_neg hx]
      have e2 : ∑ i : Fin d, (if m ≤ (i : ℕ) ∧ (i : ℕ) < m + s then hardRemainder t U / s else 0)
          = hardRemainder t U := by
        rw [Fin.sum_univ_eq_sum_range
          (fun n => if m ≤ n ∧ n < m + s then hardRemainder t U / s else 0) d,
          Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
        have : (Finset.range d).filter (fun n => m ≤ n ∧ n < m + s) = Finset.Ico m (m + s) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [this, Nat.card_Ico, nsmul_eq_mul, Nat.add_sub_cancel_left]
        field_simp
      rw [e1, e2]
      unfold hardRemainder; ring
  · have key : ∀ i : Fin d, hardVec d m s t U i = if (i : ℕ) = 0 then 1 else 0 := by
      intro i; unfold hardVec; rw [if_neg hc]
    refine ⟨fun i => ?_, ?_⟩
    · rw [key]; split_ifs <;> norm_num
    · simp_rw [key]
      rw [Fin.sum_univ_eq_sum_range (fun n => if n = 0 then (1 : ℝ) else 0) d,
        Finset.sum_ite_eq' (Finset.range d) 0]
      rw [if_pos (Finset.mem_range.mpr (by omega))]
lemma lb_hardVec_meas (d m s : ℕ) (t : ℝ) (i : Fin d) :
    Measurable fun U : Fin m → ℝ => hardVec d m s t U i := by
  have hS : MeasurableSet {U : Fin m → ℝ | (∀ j, 0 ≤ U j) ∧ 1 / 2 ≤ hardRemainder t U} := by
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (MeasurableSet.iInter fun j => measurableSet_le measurable_const (measurable_pi_apply j)).inter
      (measurableSet_le measurable_const (by unfold hardRemainder; fun_prop))
  unfold hardVec
  refine Measurable.ite hS ?_ measurable_const
  by_cases h1 : (i : ℕ) < m
  · simp only [h1, dif_pos]
    exact measurable_const.mul (measurable_pi_apply _)
  · simp only [h1, dif_neg, not_false_eq_true]
    by_cases h2 : (i : ℕ) < m + s
    · simp only [h2, if_pos]
      unfold hardRemainder; fun_prop
    · simp only [h2, if_neg, not_false_eq_true]
      exact measurable_const
lemma lb_entropy_eq (α : ℝ) (hα : 0 < α) (hα1 : α ≠ 1) {d : ℕ} (p : Law d) :
    entropy α p = Real.log (∑ i, Real.rpow (p.val i) α) / (1 - α) := by
  simp only [entropy, QAlgorithms.Papers.Independent.Advance50.P23.classicalRenyi, if_neg hα1]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [h]; exact (Real.zero_rpow hα.ne').symm
  · rfl
theorem solution (α : ℝ) (hα : NonintegerOrder α) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, 2 ≤ d₀ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 16 ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (1 < α → rateB α d ε ≤ rateA α d ε) →
      ∀ M : ℝ, 0 ≤ M → M ≤ c * rateA α d ε →
      ∀ A : Estimator (PoissonWord d), ∃ p : Law d,
        successProbability (poissonWordLaw M p) A (entropy α p) ε < (3 / 5 : ℝ≥0∞) := by
  have hα0 := hα.1
  have hα1 : α ≠ 1 := by simpa using hα.2 1
  have hR : 1 < hardRatio α := by
    unfold hardRatio
    have : 1 ≤ Real.exp (|1 - α| / 2) := Real.one_le_exp (by positivity)
    nlinarith
  obtain ⟨c₀, hc₀, HC⟩ := constructive_moment_matching α (hardRatio α) hα hR
  obtain ⟨c, hc, d₀, hd₀, ε₀, hε₀, hε₀', HD⟩ := hard_instance_parameters α hα c₀ hc₀
  refine ⟨c, hc, d₀, hd₀, ε₀, hε₀, hε₀', ?_⟩
  intro d hd ε hε hεle hAB M hM hMc A
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast le_trans hd₀ hd
  have hK2 : 2 ≤ hardK d := by
    unfold hardK
    have h1 : (1 : ℕ) < Nat.ceil (4 * Real.log (Real.exp 1 * d)) := by
      rw [Nat.lt_ceil]
      have : Real.log (Real.exp 1 * d) = 1 + Real.log d := by
        rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
      rw [this]
      have : 0 < Real.log d := Real.log_pos (by linarith)
      push_cast; linarith
    omega
  obtain ⟨ν₀, ν₁, hmatch, hm1lo, hm1hi, hmom, hratio⟩ := HC (hardK d) hK2
  have h0mem : ν₀ ∈ ({ν₀, ν₁} : Set (BoundedLaw ((hardK d : ℝ) ^ 2))) := Set.mem_insert _ _
  have h1mem : ν₁ ∈ ({ν₀, ν₁} : Set (BoundedLaw ((hardK d : ℝ) ^ 2))) :=
    Set.mem_insert_of_mem _ rfl
  have q2 : (2 : ℝ) ∈ ({(2 : ℝ), α, 2 * α} : Set ℝ) := Set.mem_insert _ _
  have qa : α ∈ ({(2 : ℝ), α, 2 * α} : Set ℝ) := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have q2a : 2 * α ∈ ({(2 : ℝ), α, 2 * α} : Set ℝ) :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
  obtain ⟨ht, hs, hms, -, hER, hsmall, htvb, hconcb, hsep⟩ :=
    HD d hd ε hε hεle hAB M hM hMc (moment ν₀ 1) (moment ν₀ α) (moment ν₁ α) hm1lo hm1hi
      (hmom ν₀ h0mem α qa).1 (hmom ν₁ h1mem α qa).2 hratio
  set t := hardT α d ε (moment ν₀ 1) (moment ν₀ α) (moment ν₁ α) with ht_def
  set m := hardM α d with hm_def
  set s := hardS α d with hs_def
  have hd1 : 1 ≤ d := by omega
  have hμ₁ : moment ν₁ 1 = moment ν₀ 1 := by
    have := hmatch 1 le_rfl (by omega)
    simpa using this.symm
  let P : (Fin m → ℝ) → Law d := fun U => ⟨hardVec d m s t U, lb_hardVec_isLaw d m s t U hd1 hs hms ht⟩
  have : IsProbabilityMeasure (hardPrior m ν₀) := by unfold hardPrior; infer_instance
  have : IsProbabilityMeasure (hardPrior m ν₁) := by unfold hardPrior; infer_instance
  have hε16 : ε ≤ 1 / 16 := le_trans hεle hε₀'
  have hcb : ENNReal.ofReal (concBound α m s t ε) ≤ 1 / 100 := by
    rw [show (1 / 100 : ℝ≥0∞) = ENNReal.ofReal (1 / 100) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
    exact ENNReal.ofReal_le_ofReal hconcb
  have H0 : hardPrior m ν₀ {θ | ε < |entropy α (P θ) - hardLevel α m s t (moment ν₀ 1) (moment ν₀ α)|} ≤ 1 / 100 := by
    calc hardPrior m ν₀ {θ | ε < |entropy α (P θ) - hardLevel α m s t (moment ν₀ 1) (moment ν₀ α)|}
          = hardPrior m ν₀ {U | ε < |Real.log (∑ i, Real.rpow (hardVec d m s t U i) α) / (1 - α) -
              hardLevel α m s t (moment ν₀ 1) (moment ν₀ α)|} := by
            congr 1; ext U; simp only [Set.mem_ofPred_eq, lb_entropy_eq α hα0 hα1, P]
        _ ≤ ENNReal.ofReal (concBound α m s t ε) :=
            hard_instance_concentration α hα0 hα1 (hardK d) ν₀ (hmom ν₀ h0mem 2 q2).2
              (hmom ν₀ h0mem (2 * α) q2a).2 d m s hs hms t ε ht hε hε16 hER
        _ ≤ 1 / 100 := hcb
  have H1 : hardPrior m ν₁ {θ | ε < |entropy α (P θ) - hardLevel α m s t (moment ν₀ 1) (moment ν₁ α)|} ≤ 1 / 100 := by
    calc hardPrior m ν₁ {θ | ε < |entropy α (P θ) - hardLevel α m s t (moment ν₀ 1) (moment ν₁ α)|}
          = hardPrior m ν₁ {U | ε < |Real.log (∑ i, Real.rpow (hardVec d m s t U i) α) / (1 - α) -
              hardLevel α m s t (moment ν₁ 1) (moment ν₁ α)|} := by
            rw [hμ₁]
            congr 1; ext U; simp only [Set.mem_ofPred_eq, lb_entropy_eq α hα0 hα1, P]
        _ ≤ ENNReal.ofReal (concBound α m s t ε) :=
            hard_instance_concentration α hα0 hα1 (hardK d) ν₁ (hmom ν₁ h1mem 2 q2).2
              (hmom ν₁ h1mem (2 * α) q2a).2 d m s hs hms t ε ht hε hε16 (by rw [hμ₁]; exact hER)
        _ ≤ 1 / 100 := hcb
  have HT : ∑' c : Fin d → ℕ, ENNReal.ofReal |(∫⁻ θ, countLaw M (P θ) {c} ∂(hardPrior m ν₀)).toReal - (∫⁻ θ, countLaw M (P θ) {c} ∂(hardPrior m ν₁)).toReal| ≤ 1 / 10 := by
    have hC := hard_instance_tv (hardK d) (by omega) ν₀ ν₁ hmatch (hmom ν₀ h0mem 2 q2).2
        (hmom ν₁ h1mem 2 q2).2 d m s hs hms t M ht hM hER hsmall
    refine le_trans hC ?_
    rw [show (1 / 10 : ℝ≥0∞) = ENNReal.ofReal (1 / 10) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
    exact ENNReal.ofReal_le_ofReal htvb
  obtain ⟨U, hU⟩ := two_prior_lower_bound α d M ε
    (hardLevel α m s t (moment ν₀ 1) (moment ν₀ α)) (hardLevel α m s t (moment ν₀ 1) (moment ν₁ α))
    hM (hardPrior m ν₀) (hardPrior m ν₁) P (fun i => lb_hardVec_meas d m s t i) hsep H0 H1 HT A
  exact ⟨P U, hU⟩
