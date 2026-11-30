-- Prove2me | solution 1 for HouseAllocLT.LowerBound.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:58:07.380638+00:00
-- url     : https://prove2.me/submissions/4cb7a167-ded9-41c7-a27f-1063365226f1

import Theorems.hex_f9.hex_f6.Thm_HouseAllocLT_LowerBound_lemma_3_2
import Theorems.hex_fc.hex_80.Thm_HouseAllocLT_LowerBound_lemma_3_3
import Theorems.hex_4e.hex_a3.Thm_HouseAllocLT_LowerBound_budget_bound
import Theorems.hex_d3.hex_02.Thm_HouseAllocLT_LowerBound_budget_limit
import Theorems.hex_fa.hex_6c.Thm_HouseAllocLT_LowerBound_rankMaximal_exists

open scoped BigOperators ENNReal Topology
open Filter Classical

namespace HouseAllocLT.LowerBound.MainAux
open HouseAllocLT.LowerBound

lemma prefixCount_rankLength {n m : ℕ} (P : Profile n m) (μ : Assignment n m)
    (hμ : Feasible P μ) : prefixCount P μ (rankLength P) = μ.card := by
  have hone : ∀ e ∈ μ, ((Finset.range (rankLength P)).filter
      (fun j => e.2 ∈ (P e.1).classes j)).card = 1 := by
    intro e he
    obtain ⟨j, hj, hjm⟩ := (hμ.1 e he).1
    rw [Finset.card_eq_one]
    refine ⟨j, ?_⟩
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hk⟩
      by_contra hne
      exact Finset.disjoint_left.mp ((P e.1).disjoint k j hne) hk hjm
    · rintro rfl
      refine ⟨lt_of_lt_of_le hj ?_, hjm⟩
      exact Finset.le_sup (f := fun i => (P i).length) (Finset.mem_univ e.1)
  calc prefixCount P μ (rankLength P)
      = ∑ j ∈ Finset.range (rankLength P), ∑ e ∈ μ,
          (if e.2 ∈ (P e.1).classes j then 1 else 0) := by
        unfold prefixCount rankCount
        simp only [Finset.card_filter]
    _ = ∑ e ∈ μ, ∑ j ∈ Finset.range (rankLength P),
          (if e.2 ∈ (P e.1).classes j then 1 else 0) := Finset.sum_comm
    _ = ∑ e ∈ μ, 1 := by
        refine Finset.sum_congr rfl (fun e he => ?_)
        rw [← Finset.card_filter]; exact hone e he
    _ = μ.card := by simp

lemma expectedPrefix_rankLength {n m : ℕ} (φ : Mechanism n m) (P : Profile n m) :
    expectedPrefix φ P (rankLength P) = expectedSize φ P := by
  unfold expectedPrefix expectedSize
  refine Finset.sum_congr rfl (fun μ _ => ?_)
  by_cases h0 : φ.prob P μ = 0
  · simp [h0]
  · rw [prefixCount_rankLength P μ (φ.supported P μ h0)]

lemma expectedSize_nonneg {n m : ℕ} (φ : Mechanism n m) (P : Profile n m) :
    0 ≤ expectedSize φ P :=
  Finset.sum_nonneg (fun μ _ => mul_nonneg (φ.nonneg P μ) (Nat.cast_nonneg _))

lemma mem_feasibleMatchings {n m : ℕ} (P : Profile n m) (μ : Assignment n m)
    (hμ : Feasible P μ) : μ ∈ feasibleMatchings P := by
  simpa [feasibleMatchings, TwoStageMatch.matchings, Feasible] using hμ

lemma benchmark_prefix_full {n : ℕ} (hn : 1 ≤ n) (ℓ : Fin n → Fin n) :
    benchmarkPrefix (prefixProfile ℓ) (rankLength (prefixProfile ℓ)) =
      maximumSize (prefixProfile ℓ) := by
  have h33 := lemma_3_3 hn
  rw [h33.2.2.2 ℓ]
  obtain ⟨μ0, hμ0⟩ := rankMaximal_exists (prefixProfile ℓ)
  have hval : ∀ μ ∈ (feasibleMatchings (prefixProfile ℓ)).filter (RankMaximal (prefixProfile ℓ)),
      prefixCount (prefixProfile ℓ) μ (rankLength (prefixProfile ℓ)) = n - deficiency ℓ := by
    intro μ hμ
    have hrm := (Finset.mem_filter.mp hμ).2
    rw [prefixCount_rankLength _ _ hrm.1]
    exact (h33.1 ℓ μ hrm).1
  have hmem : μ0 ∈ (feasibleMatchings (prefixProfile ℓ)).filter (RankMaximal (prefixProfile ℓ)) :=
    Finset.mem_filter.mpr ⟨mem_feasibleMatchings _ _ hμ0.1, hμ0⟩
  apply le_antisymm
  · exact Finset.sup_le (fun μ hμ => (hval μ hμ).le)
  · exact Finset.le_sup_of_le hmem (hval μ0 hmem).ge

lemma benchmark_zero {n m : ℕ} (P : Profile n m) : benchmarkPrefix P 0 = 0 := by
  simp [benchmarkPrefix, prefixCount]

/-- Per-profile consequence of a finite approximation ratio. -/
lemma per_profile {n : ℕ} (hn : 1 ≤ n) (φ : Mechanism n n) (hfin : approximationRatio φ ≠ ⊤)
    (ℓ : Fin n → Fin n) :
    (maximumSize (prefixProfile ℓ) : ℝ) ≤
      (approximationRatio φ).toReal * expectedSize φ (prefixProfile ℓ) := by
  set P := prefixProfile ℓ
  set h := rankLength P
  have hb := benchmark_prefix_full hn ℓ
  rcases Nat.eq_zero_or_pos (maximumSize P) with h0 | hpos
  · rw [h0]; simp only [Nat.cast_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (expectedSize_nonneg _ _)
  have hbpos : 0 < benchmarkPrefix P h := by rw [hb]; exact hpos
  have h1 : 1 ≤ h := by
    by_contra hh
    have : h = 0 := by omega
    rw [this, benchmark_zero] at hbpos
    exact lt_irrefl 0 hbpos
  have hterm : (benchmarkPrefix P h : ℝ≥0∞) / ENNReal.ofReal (expectedPrefix φ P h) ≤
      approximationRatio φ :=
    le_iSup_of_le P (le_iSup_of_le h (le_iSup_of_le (⟨h1, le_rfl, hbpos⟩ :
      1 ≤ h ∧ h ≤ rankLength P ∧ 0 < benchmarkPrefix P h) le_rfl))
  rw [expectedPrefix_rankLength, hb] at hterm
  set X := expectedSize φ P
  have hX0 : ENNReal.ofReal X ≠ 0 := by
    intro hz
    rw [hz, ENNReal.div_zero (by exact_mod_cast hpos.ne')] at hterm
    exact hfin (top_le_iff.mp hterm)
  have hle : (maximumSize P : ℝ≥0∞) ≤ approximationRatio φ * ENNReal.ofReal X :=
    (ENNReal.div_le_iff hX0 ENNReal.ofReal_ne_top).mp hterm
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (expectedSize_nonneg _ _)] at this
  simpa using this

lemma part1 (n : ℕ) (hn : 2 ≤ n) (φ : Mechanism n n) (hφ : IsLT φ) :
    ENNReal.ofReal (((n : ℝ) - deviationBound n) / B n) ≤ approximationRatio φ := by
  by_cases hfin : approximationRatio φ = ⊤
  · rw [hfin]; exact le_top
  have hn1 : 1 ≤ n := by omega
  have hLT : IsLTOn φ (prefixDomain n) := fun P _ i R _ => hφ P i R
  obtain ⟨x, hx, hsum, havg⟩ := lemma_3_2 hn1 φ hLT
  have hB := budget_bound hn x hx hsum
  have hB0 : 0 ≤ B n := by
    have := budget_bound hn (fun _ => 0) (fun j => ⟨le_rfl, by positivity⟩) (by simp)
    simpa using this
  have h33 := (lemma_3_3 hn1).2.2.1
  set a := (approximationRatio φ).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  -- average the per-profile inequality
  have hnn : (0 : ℝ) < (n : ℝ) ^ n := by positivity
  have havgle : profileAverage (fun ℓ : Fin n → Fin n => (maximumSize (prefixProfile ℓ) : ℝ)) ≤
      a * profileAverage (fun ℓ => expectedSize φ (prefixProfile ℓ)) := by
    unfold profileAverage
    rw [mul_div_assoc', Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ hnn.le
    exact Finset.sum_le_sum (fun ℓ _ => per_profile hn1 φ hfin ℓ)
  have key : (n : ℝ) - deviationBound n ≤ a * B n := by
    calc (n : ℝ) - deviationBound n ≤ _ := h33
      _ ≤ _ := havgle
      _ = a * ∑ j, ((n - j.val : ℕ) : ℝ) * x j := by rw [havg]
      _ ≤ a * B n := mul_le_mul_of_nonneg_left hB ha
  have hdiv : ((n : ℝ) - deviationBound n) / B n ≤ a := by
    rcases hB0.lt_or_eq with hBp | hBz
    · rw [div_le_iff₀ hBp]; linarith
    · rw [← hBz, div_zero]; exact ha
  calc ENNReal.ofReal (((n : ℝ) - deviationBound n) / B n) ≤ ENNReal.ofReal a :=
        ENNReal.ofReal_le_ofReal hdiv
    _ = approximationRatio φ := ENNReal.ofReal_toReal hfin

lemma log_div_tendsto :
    Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (2 * (n : ℝ))) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 2 (-2) 1 (by norm_num)
  have hc : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  refine (h.comp hc).congr' ?_
  filter_upwards with n
  simp only [Function.comp, pow_one]
  congr 1; ring

lemma dev_div_tendsto :
    Tendsto (fun n : ℕ => deviationBound n / (n : ℝ)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ => Real.sqrt (Real.log ((n : ℝ) + 1) / (2 * (n : ℝ)))) atTop
      (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp log_div_tendsto
    simpa only [Function.comp_def, Real.sqrt_zero] using this
  refine h0.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  unfold deviationBound
  calc Real.sqrt (Real.log ((n : ℝ) + 1) / (2 * (n : ℝ)))
      = Real.sqrt (((n : ℝ) * Real.log ((n : ℝ) + 1) / 2) / (n : ℝ) ^ 2) := by
        congr 1; field_simp
    _ = Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 1) / 2) / Real.sqrt ((n : ℝ) ^ 2) :=
        Real.sqrt_div' _ (by positivity)
    _ = _ := by rw [Real.sqrt_sq hnpos.le]

lemma ratio_tendsto :
    Tendsto (fun n : ℕ => ENNReal.ofReal (((n : ℝ) - deviationBound n) / B n)) atTop
      (𝓝 lowerBoundConstant) := by
  unfold lowerBoundConstant
  apply ENNReal.tendsto_ofReal
  have hnum : Tendsto (fun n : ℕ => 1 - deviationBound n / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub dev_div_tendsto
  have hne : (1 : ℝ) - Real.exp (-1) ≠ 0 := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hq := hnum.div budget_limit hne
  have hval : (1 - 0) / (1 - Real.exp (-1)) = Real.exp 1 / (Real.exp 1 - 1) := by
    have he : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    have hgt : 1 < Real.exp 1 := by
      have := Real.add_one_lt_exp (x := 1) (by norm_num); linarith
    rw [he, sub_zero]
    field_simp
  rw [hval] at hq
  refine hq.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (n : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply]
  rw [one_sub_div hnpos, div_div_div_cancel_right₀ hnpos]

end HouseAllocLT.LowerBound.MainAux

open HouseAllocLT.LowerBound HouseAllocLT.LowerBound.MainAux in
theorem solution :
    (∀ (n : ℕ), 2 ≤ n → ∀ φ : Mechanism n n, IsLT φ →
      ENNReal.ofReal (((n : ℝ) - deviationBound n) / B n) ≤ approximationRatio φ) ∧
    (∀ φ : (∀ n : ℕ, Mechanism n n), (∀ n, 2 ≤ n → IsLT (φ n)) →
      lowerBoundConstant ≤ Filter.liminf (fun n => approximationRatio (φ n)) atTop) ∧
    (∀ φ : MechanismFamily, (∀ n m, 1 ≤ n → 1 ≤ m → IsLT (φ n m)) →
      lowerBoundConstant ≤ uniformRatio φ) := by
  refine ⟨part1, ?_, ?_⟩
  · intro φ hφ
    calc lowerBoundConstant
        = Filter.liminf (fun n : ℕ => ENNReal.ofReal (((n : ℝ) - deviationBound n) / B n))
            atTop := ratio_tendsto.liminf_eq.symm
      _ ≤ Filter.liminf (fun n => approximationRatio (φ n)) atTop :=
        Filter.liminf_le_liminf (eventually_atTop.2 ⟨2, fun n hn => part1 n hn (φ n) (hφ n hn)⟩)
  · intro φ hφ
    refine le_of_tendsto ratio_tendsto (eventually_atTop.2 ⟨2, fun n hn => ?_⟩)
    calc ENNReal.ofReal (((n : ℝ) - deviationBound n) / B n) ≤ approximationRatio (φ n n) :=
          part1 n hn (φ n n) (hφ n n (by omega) (by omega))
      _ ≤ uniformRatio φ := by
          unfold uniformRatio
          exact le_iSup_of_le n (le_iSup_of_le n (le_iSup_of_le
            (⟨by omega, by omega⟩ : 1 ≤ n ∧ 1 ≤ n) le_rfl))
