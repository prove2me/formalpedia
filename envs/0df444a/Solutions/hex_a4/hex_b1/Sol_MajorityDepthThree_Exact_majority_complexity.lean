-- Prove2me | solution 1 for MajorityDepthThree.Exact.majority_complexity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:19:23.246733+00:00
-- url     : https://prove2.me/submissions/43c06348-5887-441a-8ef3-ad50bdb38ccc

import Theorems.hex_36.hex_e4.Thm_MajorityDepthThree_Exact_sharp_threshold_count
import Theorems.hex_1d.hex_c8.Thm_MajorityDepthThree_Exact_circuit_count_lower_bound
import Theorems.hex_c3.hex_c3.Thm_MajorityDepthThree_Exact_monotone_permutation_cover
import Theorems.hex_79.hex_cc.Thm_MajorityDepthThree_Exact_Glue_padded_majority

set_option autoImplicit false

namespace MajorityDepthThree.Exact.MainAux

open MajorityDepthThree.Exact Filter Topology

/-! ### Real-number facts -/

lemma six_quarter (n : ℕ) :
    (6 : ℝ) ^ ((n : ℝ) / 4) = (2 : ℝ) ^ ((n : ℝ) / 2) * (3 / 2 : ℝ) ^ ((n : ℝ) / 4) := by
  rw [show (6 : ℝ) = 4 * (3 / 2) by norm_num, Real.mul_rpow (by norm_num) (by norm_num),
    show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  congr 2; ring

lemma base_pos : 0 < exponentialBase := by
  unfold exponentialBase; positivity

lemma base_pow (n : ℕ) : exponentialBase ^ n * (6 : ℝ) ^ ((n : ℝ) / 4) = 2 ^ n := by
  unfold exponentialBase
  rw [div_pow, ← Real.rpow_natCast ((6 : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul (by norm_num)]
  have h : (0 : ℝ) < (6 : ℝ) ^ ((1 / 4 : ℝ) * n) := by positivity
  rw [show (n : ℝ) / 4 = (1 / 4 : ℝ) * n by ring]
  field_simp

lemma counting_le (n : ℕ) :
    countingBound n (majorityThreshold n) ≤ 2 * (6 : ℝ) ^ ((n : ℝ) / 4) := by
  unfold countingBound majorityThreshold
  set u := (n + 1) / 2
  have hu1 : (u : ℝ) ≤ (n : ℝ) / 2 + 1 / 2 := by
    have : (u : ℝ) * 2 ≤ n + 1 := by exact_mod_cast (by omega : u * 2 ≤ n + 1)
    linarith
  have hu2 : (((n - u : ℕ) : ℝ)) / 2 ≤ (n : ℝ) / 4 := by
    have : ((n - u : ℕ) : ℝ) * 2 ≤ n := by exact_mod_cast (by omega : (n - u) * 2 ≤ n)
    linarith
  have e1 : (2 : ℝ) ^ u ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * 2 := by
    rw [← Real.rpow_natCast]
    calc (2 : ℝ) ^ (u : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2 + 1 / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hu1
      _ = (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_add (by norm_num) _ _
      _ ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * 2 := by
          gcongr
          calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
  have e2 : (3 / 2 : ℝ) ^ ((((n - u : ℕ) : ℝ)) / 2) ≤ (3 / 2 : ℝ) ^ ((n : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hu2
  rw [six_quarter]
  have hA : 0 < (2 : ℝ) ^ ((n : ℝ) / 2) := by positivity
  have hB : 0 ≤ (3 / 2 : ℝ) ^ ((((n - u : ℕ) : ℝ)) / 2) := by positivity
  calc (2 : ℝ) ^ u * (3 / 2 : ℝ) ^ ((((n - u : ℕ) : ℝ)) / 2)
      ≤ ((2 : ℝ) ^ ((n : ℝ) / 2) * 2) * (3 / 2 : ℝ) ^ ((n : ℝ) / 4) :=
        mul_le_mul e1 e2 hB (by positivity)
    _ = 2 * ((2 : ℝ) ^ ((n : ℝ) / 2) * (3 / 2 : ℝ) ^ ((n : ℝ) / 4)) := by ring

lemma counting_pos (n t : ℕ) : 0 < countingBound n t := by
  unfold countingBound; positivity

lemma central_binom_ge (n : ℕ) : (2 : ℝ) ^ n ≤ ((n : ℝ) + 1) * (Nat.choose n (n / 2) : ℝ) := by
  have h : (2 ^ n : ℕ) ≤ (n + 1) * Nat.choose n (n / 2) := by
    rw [← Nat.sum_range_choose]
    calc (∑ m ∈ Finset.range (n + 1), n.choose m)
        ≤ ∑ _m ∈ Finset.range (n + 1), n.choose (n / 2) :=
          Finset.sum_le_sum (fun m _ => Nat.choose_le_middle m n)
      _ = (n + 1) * Nat.choose n (n / 2) := by simp
  exact_mod_cast h

/-- lower bound for the central ratio -/
lemma lower_ratio (n : ℕ) :
    exponentialBase ^ n / (2 * ((n : ℝ) + 1)) ≤
      (Nat.choose n (n / 2) : ℝ) / countingBound n (majorityThreshold n) := by
  have hc := counting_le n
  have hcp := counting_pos n (majorityThreshold n)
  have hb := central_binom_ge n
  have hbp := base_pos
  have h6 : 0 < (6 : ℝ) ^ ((n : ℝ) / 4) := by positivity
  have hbase := base_pow n
  rw [div_le_div_iff₀ (by positivity) hcp]
  -- a^n * cb ≤ a^n * 2 * 6^(n/4) = 2 * 2^n ≤ 2 (n+1) binom
  calc exponentialBase ^ n * countingBound n (majorityThreshold n)
      ≤ exponentialBase ^ n * (2 * (6 : ℝ) ^ ((n : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 2 * 2 ^ n := by rw [← hbase]; ring
    _ ≤ (Nat.choose n (n / 2) : ℝ) * (2 * ((n : ℝ) + 1)) := by nlinarith

lemma upper_ratio (n : ℕ) :
    (Nat.choose n (majorityThreshold n) : ℝ) / ((6 ^ (n / 4) : ℕ) : ℝ) ≤
      6 * exponentialBase ^ n := by
  have hb : (Nat.choose n (majorityThreshold n) : ℝ) ≤ 2 ^ n := by
    exact_mod_cast Nat.choose_le_two_pow n _
  have hbase := base_pow n
  have h6pos : (0 : ℝ) < ((6 ^ (n / 4) : ℕ) : ℝ) := by positivity
  have h66 : (6 : ℝ) ^ ((n : ℝ) / 4) ≤ 6 * ((6 ^ (n / 4) : ℕ) : ℝ) := by
    push_cast
    rw [← Real.rpow_natCast, show (6 : ℝ) * (6 : ℝ) ^ (((n / 4 : ℕ) : ℝ)) =
      (6 : ℝ) ^ (((n / 4 : ℕ) : ℝ) + 1) by rw [Real.rpow_add_one (by norm_num)]; ring]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (n : ℝ) < 4 * ((n / 4 : ℕ) : ℝ) + 4 := by
      exact_mod_cast (by omega : n < 4 * (n / 4) + 4)
    linarith
  rw [div_le_iff₀ h6pos]
  have ha : 0 ≤ exponentialBase ^ n := (pow_pos base_pos n).le
  calc (Nat.choose n (majorityThreshold n) : ℝ) ≤ 2 ^ n := hb
    _ = exponentialBase ^ n * (6 : ℝ) ^ ((n : ℝ) / 4) := hbase.symm
    _ ≤ exponentialBase ^ n * (6 * ((6 ^ (n / 4) : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left h66 ha
    _ = 6 * exponentialBase ^ n * ((6 ^ (n / 4) : ℕ) : ℝ) := by ring

/-! ### Circuits -/

lemma computes_pos {n : ℕ} (C : Circuit (Fin n))
    (hC : ComputesThreshold Finset.univ (majorityThreshold n) C) : 0 < C.length := by
  have h := (hC Finset.univ (Finset.Subset.refl _)).2 (by
    rw [Finset.card_univ, Fintype.card_fin]; unfold majorityThreshold; omega)
  obtain ⟨F, hF, -⟩ := h
  exact List.length_pos_of_mem hF

lemma zero_circuit : ∃ C : Circuit (Fin 0), CircuitValid Finset.univ 3 C ∧ CircuitMonotone C ∧
    ComputesThreshold Finset.univ (majorityThreshold 0) C ∧ C.length = 1 := by
  refine ⟨[∅], ?_, ?_, ?_, rfl⟩
  · intro F hF
    simp only [List.mem_singleton] at hF
    subst hF
    exact ⟨fun c hc => by simp at hc, fun c hc => by simp at hc⟩
  · intro F hF
    simp only [List.mem_singleton] at hF
    subst hF
    intro c hc; simp at hc
  · intro S _
    constructor
    · intro _; exact Nat.zero_le _
    · intro _
      refine ⟨∅, List.mem_singleton_self _, ?_⟩
      unfold transversals
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.filter_true,
        Finset.mem_powerset]
      exact Finset.subset_univ _

lemma mono_circuit (K : ℝ) (d : ℕ)
    (hcov : ∀ (n t k : ℕ), 1 ≤ n → 1 ≤ k → t ≤ n →
      (∀ F : CNF (Fin n), ValidCNF Finset.univ F → Width k F → Monotone F →
        Threshold Finset.univ F t → 0 < theta Finset.univ F t →
        ∃ C : Circuit (Fin n), CircuitValid Finset.univ k C ∧ CircuitMonotone C ∧
          ComputesThreshold Finset.univ t C ∧ PermutationsOf F C ∧
          (C.length : ℝ) ≤ K * ((n : ℝ) + 1)^d *
            (Nat.choose n t : ℝ) / (theta Finset.univ F t : ℝ)) ∧
      (∀ F : CNF (Fin n), Extremal Finset.univ F t k → Monotone F →
        ∃ C : Circuit (Fin n), CircuitValid Finset.univ k C ∧ CircuitMonotone C ∧
          ComputesThreshold Finset.univ t C ∧ PermutationsOf F C ∧
          (C.length : ℝ) ≤ K * ((n : ℝ) + 1)^d *
            (Nat.choose n t : ℝ) / (thetaMax (Finset.univ : Finset (Fin n)) t k : ℝ)))
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : Circuit (Fin n), CircuitValid Finset.univ 3 C ∧ CircuitMonotone C ∧
      ComputesThreshold Finset.univ (majorityThreshold n) C ∧
      (C.length : ℝ) ≤ K * ((n : ℝ) + 1)^d *
        (Nat.choose n (majorityThreshold n) : ℝ) / ((6 ^ (n / 4) : ℕ) : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := Glue.padded_majority n
  have ht : majorityThreshold n ≤ n := by unfold majorityThreshold; omega
  obtain ⟨C, hv, hmono, hc, -, hlen⟩ := (hcov n (majorityThreshold n) 3 hn (by norm_num) ht).1
    (paddedMajorityCNF n) h1 h2 h3 h4 (by rw [h5]; positivity)
  exact ⟨C, hv, hmono, hc, by rw [h5] at hlen; exact hlen⟩

end MajorityDepthThree.Exact.MainAux

open MajorityDepthThree.Exact MajorityDepthThree.Exact.MainAux Filter Topology

theorem solution  :
    (∀ n : ℕ,
      (Nat.choose n (n / 2) : ℝ) / countingBound n (majorityThreshold n) ≤ (majoritySize n : ℝ) ∧
      majoritySize n ≤ monotoneMajoritySize n ∧
      0 < majoritySize n ∧
      (∃ C : Circuit (Fin n), CircuitValid Finset.univ 3 C ∧
        ComputesThreshold Finset.univ (majorityThreshold n) C ∧ C.length = majoritySize n) ∧
      (∃ C : Circuit (Fin n), CircuitValid Finset.univ 3 C ∧ CircuitMonotone C ∧
        ComputesThreshold Finset.univ (majorityThreshold n) C ∧ C.length = monotoneMajoritySize n)) ∧
    (∃ constant : ℝ, 0 < constant ∧ ∃ degree : ℕ, ∀ n : ℕ,
      (monotoneMajoritySize n : ℝ) ≤ constant * ((n : ℝ) + 1)^degree * exponentialBase^n) ∧
    Filter.Tendsto (fun n : ℕ => Real.log (majoritySize n : ℝ) / (n : ℝ))
      Filter.atTop (nhds (Real.log exponentialBase)) ∧
    Filter.Tendsto (fun n : ℕ => Real.log (monotoneMajoritySize n : ℝ) / (n : ℝ))
      Filter.atTop (nhds (Real.log exponentialBase)) ∧
    majoritySize 0 = 1 ∧ monotoneMajoritySize 0 = 1 := by
  obtain ⟨K, hK, d, hcov⟩ := monotone_permutation_cover
  -- existence of a monotone circuit for every n
  have hex : ∀ n : ℕ, ∃ C : Circuit (Fin n), CircuitValid Finset.univ 3 C ∧ CircuitMonotone C ∧
      ComputesThreshold Finset.univ (majorityThreshold n) C := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨C, a, b, c, -⟩ := zero_circuit; exact ⟨C, a, b, c⟩
    · obtain ⟨C, a, b, c, -⟩ := mono_circuit K d hcov n hn; exact ⟨C, a, b, c⟩
  -- the defining sets
  have memG : ∀ n : ℕ, ∃ C : Circuit (Fin n), CircuitValid Finset.univ 3 C ∧
      ComputesThreshold Finset.univ (majorityThreshold n) C ∧ C.length = majoritySize n := by
    intro n
    obtain ⟨C, hv, hm, hc⟩ := hex n
    have hne : ({s : ℕ | ∃ C : Circuit (Fin n), CircuitValid Finset.univ 3 C ∧
        ComputesThreshold Finset.univ (majorityThreshold n) C ∧
        (false = true → CircuitMonotone C) ∧ C.length = s}).Nonempty :=
      ⟨C.length, C, hv, hc, fun h => absurd h (by decide), rfl⟩
    obtain ⟨C', hv', hc', -, hl'⟩ := Nat.sInf_mem hne
    exact ⟨C', hv', hc', hl'⟩
  have memM : ∀ n : ℕ, ∃ C : Circuit (Fin n), CircuitValid Finset.univ 3 C ∧ CircuitMonotone C ∧
      ComputesThreshold Finset.univ (majorityThreshold n) C ∧
      C.length = monotoneMajoritySize n := by
    intro n
    obtain ⟨C, hv, hm, hc⟩ := hex n
    have hne : ({s : ℕ | ∃ C : Circuit (Fin n), CircuitValid Finset.univ 3 C ∧
        ComputesThreshold Finset.univ (majorityThreshold n) C ∧
        (true = true → CircuitMonotone C) ∧ C.length = s}).Nonempty :=
      ⟨C.length, C, hv, hc, fun _ => hm, rfl⟩
    obtain ⟨C', hv', hc', hm', hl'⟩ := Nat.sInf_mem hne
    exact ⟨C', hv', hm' rfl, hc', hl'⟩
  have leG : ∀ n (C : Circuit (Fin n)), CircuitValid Finset.univ 3 C →
      ComputesThreshold Finset.univ (majorityThreshold n) C → majoritySize n ≤ C.length := by
    intro n C hv hc
    exact Nat.sInf_le ⟨C, hv, hc, fun h => absurd h (by decide), rfl⟩
  have leM : ∀ n (C : Circuit (Fin n)), CircuitValid Finset.univ 3 C → CircuitMonotone C →
      ComputesThreshold Finset.univ (majorityThreshold n) C →
      monotoneMajoritySize n ≤ C.length := by
    intro n C hv hm hc
    exact Nat.sInf_le ⟨C, hv, hc, fun _ => hm, rfl⟩
  have sle : ∀ n, majoritySize n ≤ monotoneMajoritySize n := by
    intro n
    obtain ⟨C, hv, hm, hc, hl⟩ := memM n
    rw [← hl]; exact leG n C hv hc
  have spos : ∀ n, 0 < majoritySize n := by
    intro n
    obtain ⟨C, hv, hc, hl⟩ := memG n
    rw [← hl]; exact computes_pos C hc
  -- finite lower bound
  have lower : ∀ n : ℕ,
      (Nat.choose n (n / 2) : ℝ) / countingBound n (majorityThreshold n) ≤
        (majoritySize n : ℝ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h1 : (1 : ℝ) ≤ majoritySize 0 := by exact_mod_cast spos 0
      have : countingBound 0 (majorityThreshold 0) = 1 := by
        unfold countingBound majorityThreshold; norm_num
      rw [this]; simpa using h1
    · obtain ⟨C, hv, hc, hl⟩ := memG n
      have ht : majorityThreshold n ≤ n := by unfold majorityThreshold; omega
      obtain ⟨htm, -, hbd⟩ := circuit_count_lower_bound n (majorityThreshold n) 3 hn
        (by norm_num) ht
      have hb := hbd C hv hc
      rw [hl] at hb
      have hsym : Nat.choose n (n / 2) = Nat.choose n (majorityThreshold n) := by
        rw [← Nat.choose_symm (Nat.div_le_self n 2)]
        congr 1; unfold majorityThreshold; omega
      -- thetaMax ≤ countingBound
      have hmax : (thetaMax (Finset.univ : Finset (Fin n)) (majorityThreshold n) 3 : ℝ) ≤
          countingBound n (majorityThreshold n) := by
        unfold thetaMax
        rcases (candidates (Finset.univ : Finset (Fin n)) (majorityThreshold n) 3).eq_empty_or_nonempty
          with he | hne
        · rw [he, Finset.sup_empty, Nat.bot_eq_zero, Nat.cast_zero]; exact (counting_pos _ _).le
        · obtain ⟨F, hF, hFeq⟩ := Finset.exists_mem_eq_sup _ hne
            (fun F => theta (Finset.univ : Finset (Fin n)) F (majorityThreshold n))
          rw [hFeq]
          classical
          simp only [candidates, Finset.mem_filter] at hF
          obtain ⟨-, hv', hw', hth'⟩ := hF
          exact sharp_threshold_count.1 n _ F ht hv' hw' hth'
      have htm' : (0 : ℝ) < thetaMax (Finset.univ : Finset (Fin n)) (majorityThreshold n) 3 := by
        exact_mod_cast htm
      rw [hsym]
      calc (Nat.choose n (majorityThreshold n) : ℝ) / countingBound n (majorityThreshold n)
          ≤ (Nat.choose n (majorityThreshold n) : ℝ) /
              (thetaMax (Finset.univ : Finset (Fin n)) (majorityThreshold n) 3 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) htm' hmax
        _ ≤ _ := hb
  -- polynomial upper bound
  have upper : ∀ n : ℕ, (monotoneMajoritySize n : ℝ) ≤
      (6 * K + 1) * ((n : ℝ) + 1) ^ d * exponentialBase ^ n := by
    intro n
    have hpow : 0 ≤ ((n : ℝ) + 1) ^ d * exponentialBase ^ n :=
      mul_nonneg (by positivity) (pow_pos base_pos n).le
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨C, hv, hm, hc, hl⟩ := zero_circuit
      have := leM 0 C hv hm hc
      rw [hl] at this
      have h1 : (monotoneMajoritySize 0 : ℝ) ≤ 1 := by exact_mod_cast this
      simp only [Nat.cast_zero, zero_add, one_pow, pow_zero, mul_one]
      linarith
    · obtain ⟨C, hv, hm, hc, hl⟩ := mono_circuit K d hcov n hn
      have h1 : (monotoneMajoritySize n : ℝ) ≤ C.length := by exact_mod_cast leM n C hv hm hc
      have h2 := upper_ratio n
      have hKn : 0 ≤ K * ((n : ℝ) + 1) ^ d := by positivity
      calc (monotoneMajoritySize n : ℝ) ≤ C.length := h1
        _ ≤ K * ((n : ℝ) + 1) ^ d * (Nat.choose n (majorityThreshold n) : ℝ) /
              ((6 ^ (n / 4) : ℕ) : ℝ) := hl
        _ = K * ((n : ℝ) + 1) ^ d * ((Nat.choose n (majorityThreshold n) : ℝ) /
              ((6 ^ (n / 4) : ℕ) : ℝ)) := by ring
        _ ≤ K * ((n : ℝ) + 1) ^ d * (6 * exponentialBase ^ n) :=
            mul_le_mul_of_nonneg_left h2 hKn
        _ = 6 * K * (((n : ℝ) + 1) ^ d * exponentialBase ^ n) := by ring
        _ ≤ (6 * K + 1) * (((n : ℝ) + 1) ^ d * exponentialBase ^ n) :=
            mul_le_mul_of_nonneg_right (by linarith) hpow
        _ = _ := by ring
  -- limits
  set K' := 6 * K + 1 with hK'
  have hK'pos : 0 < K' := by linarith
  have hlogn : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
    have hc : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    refine (h.comp hc).congr' ?_
    filter_upwards with n
    simp
  have hconst : ∀ c : ℝ, Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (𝓝 0) :=
    fun c => tendsto_const_div_atTop_nhds_zero_nat c
  have hlow : Tendsto (fun n : ℕ => Real.log exponentialBase -
      (Real.log 2 + Real.log ((n : ℝ) + 1)) / (n : ℝ)) atTop (𝓝 (Real.log exponentialBase)) := by
    have : Tendsto (fun n : ℕ => (Real.log 2 + Real.log ((n : ℝ) + 1)) / (n : ℝ)) atTop (𝓝 0) := by
      have := (hconst (Real.log 2)).add hlogn
      simp only [add_zero] at this
      refine this.congr' ?_
      filter_upwards with n
      ring
    simpa using (tendsto_const_nhds (x := Real.log exponentialBase)).sub this
  have hup : Tendsto (fun n : ℕ => Real.log exponentialBase +
      (Real.log K' + d * Real.log ((n : ℝ) + 1)) / (n : ℝ)) atTop (𝓝 (Real.log exponentialBase)) := by
    have : Tendsto (fun n : ℕ => (Real.log K' + d * Real.log ((n : ℝ) + 1)) / (n : ℝ))
        atTop (𝓝 0) := by
      have := (hconst (Real.log K')).add (hlogn.const_mul (d : ℝ))
      simp only [mul_zero, add_zero] at this
      refine this.congr' ?_
      filter_upwards with n
      ring
    simpa using (tendsto_const_nhds (x := Real.log exponentialBase)).add this
  -- sandwich for any sequence between the lower ratio and the upper bound
  have squeeze : ∀ s : ℕ → ℕ, (∀ n, (Nat.choose n (n / 2) : ℝ) /
        countingBound n (majorityThreshold n) ≤ (s n : ℝ)) →
      (∀ n, (s n : ℝ) ≤ K' * ((n : ℝ) + 1) ^ d * exponentialBase ^ n) →
      Tendsto (fun n : ℕ => Real.log (s n : ℝ) / (n : ℝ)) atTop
        (𝓝 (Real.log exponentialBase)) := by
    intro s hl hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have hL := (lower_ratio n).trans (hl n)
      have hpos : 0 < exponentialBase ^ n / (2 * ((n : ℝ) + 1)) := by
        have := base_pos; positivity
      have hlog := Real.log_le_log hpos hL
      rw [Real.log_div (pow_pos base_pos n).ne' (by positivity), Real.log_pow,
        Real.log_mul (by norm_num) (by positivity)] at hlog
      rw [le_div_iff₀ hnpos]
      have : (Real.log exponentialBase - (Real.log 2 + Real.log ((n : ℝ) + 1)) / (n : ℝ)) * n =
          n * Real.log exponentialBase - (Real.log 2 + Real.log ((n : ℝ) + 1)) := by
        field_simp
      rw [this]; linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have hspos : (0 : ℝ) < s n := by
        have hL := (lower_ratio n).trans (hl n)
        have : 0 < exponentialBase ^ n / (2 * ((n : ℝ) + 1)) := by
          have := base_pos; positivity
        linarith
      have hlog := Real.log_le_log hspos (hu n)
      rw [Real.log_mul (by positivity) (pow_pos base_pos n).ne', Real.log_mul hK'pos.ne'
        (by positivity), Real.log_pow, Real.log_pow] at hlog
      rw [div_le_iff₀ hnpos]
      have : (Real.log exponentialBase + (Real.log K' + d * Real.log ((n : ℝ) + 1)) / (n : ℝ)) * n
          = n * Real.log exponentialBase + (Real.log K' + d * Real.log ((n : ℝ) + 1)) := by
        field_simp
      rw [this]; linarith
  have zG : majoritySize 0 = 1 := by
    obtain ⟨C, hv, hm, hc, hl⟩ := zero_circuit
    have h1 := leG 0 C hv hc
    rw [hl] at h1
    have := spos 0
    omega
  have zM : monotoneMajoritySize 0 = 1 := by
    obtain ⟨C, hv, hm, hc, hl⟩ := zero_circuit
    have h1 := leM 0 C hv hm hc
    rw [hl] at h1
    have := (spos 0).trans_le (sle 0)
    omega
  refine ⟨fun n => ⟨lower n, sle n, spos n, memG n, memM n⟩, ⟨K', hK'pos, d, upper⟩,
    squeeze majoritySize lower (fun n => (by exact_mod_cast sle n : (majoritySize n : ℝ) ≤
      monotoneMajoritySize n).trans (upper n)),
    squeeze monotoneMajoritySize (fun n => (lower n).trans (by exact_mod_cast sle n)) upper,
    zG, zM⟩
