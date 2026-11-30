-- Prove2me | solution 1 for FoundationsRL.DECLowerExamples.embedded_mab_dec_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:53:18.465058+00:00
-- url     : https://prove2.me/submissions/379ca415-e2e1-439e-860a-35fe02d45e6d

import Mathlib
import Definitions.hex_89.hex_5a.Def_FoundationsRL_DECLower_hellingerSq
import Definitions.hex_93.hex_d0.Def_FoundationsRL_DECLowerExamples_suboptGap
import Definitions.hex_33.hex_54.Def_FoundationsRL_DECLowerExamples_constrainedDECRef

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Some `π_i` receives mass at most `1/N`. -/
lemma exists_small_mass {D : Type*} [MeasurableSpace D] [MeasurableSingletonClass D]
    (N : ℕ) (hN : 1 ≤ N) (πs : Fin N → D) (hπs : Function.Injective πs)
    (p : Measure D) [IsProbabilityMeasure p] :
    ∃ i, p {πs i} ≤ (N : ℝ≥0∞)⁻¹ := by
  by_contra h
  push Not at h
  have hsum : ∑ i, p {πs i} = p (⋃ i, {πs i}) := by
    rw [measure_iUnion]
    · simp [tsum_fintype]
    · intro i j hij
      simpa [Set.disjoint_singleton] using hπs.ne hij
    · intro i; exact measurableSet_singleton _
  have hle : ∑ i, p {πs i} ≤ 1 := hsum ▸ prob_le_one
  have hlt : ∑ _i : Fin N, (N : ℝ≥0∞)⁻¹ < ∑ i, p {πs i} := by
    apply ENNReal.sum_lt_sum_of_nonempty
    · exact ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    · intro i _; exact h i
  have : ∑ _i : Fin N, (N : ℝ≥0∞)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast (by omega : N ≠ 0)) (ENNReal.natCast_ne_top N)
  rw [this] at hlt
  exact absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)

theorem solution {D O : Type*} [MeasurableSpace D] [MeasurableSingletonClass D]
    [MeasurableSpace O] (Ms : Set (Kernel D (ℝ × O))) (Mhat : Kernel D (ℝ × O))
    (N : ℕ) (hN : 2 ≤ N) (Mi : Fin N → Kernel D (ℝ × O)) (πs : Fin N → D)
    (hMi : ∀ i, Mi i ∈ Ms) (hπs : Function.Injective πs) (α β : ℝ≥0)
    (h1 : ∀ i π, FoundationsRL.DECLower.hellingerSq (Mi i π) (Mhat π) ≤
      ({πs i} : Set D).indicator (fun _ => (β : ℝ≥0∞) ^ 2) π)
    (h2 : ∀ i π, ({πs i}ᶜ : Set D).indicator (fun _ => (α : ℝ≥0∞)) π ≤
      FoundationsRL.DECLowerExamples.suboptGap (Mi i) π)
    (ε : ℝ) :
    (if (β : ℝ) / Real.sqrt N ≤ ε then (α : ℝ≥0∞) / 2 else 0) ≤
      FoundationsRL.DECLowerExamples.constrainedDECRef ε Ms Mhat := by
  split_ifs with hε
  swap
  · exact bot_le
  unfold FoundationsRL.DECLowerExamples.constrainedDECRef
  refine le_iInf fun p => ?_
  obtain ⟨i, hi⟩ := exists_small_mass N (by omega) πs hπs (p : Measure D)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  -- feasibility
  have hfeas : ∫⁻ d, FoundationsRL.DECLower.hellingerSq (Mi i d) (Mhat d) ∂(p : Measure D) ≤
      ENNReal.ofReal (ε ^ 2) := by
    calc ∫⁻ d, FoundationsRL.DECLower.hellingerSq (Mi i d) (Mhat d) ∂(p : Measure D)
        ≤ ∫⁻ d, ({πs i} : Set D).indicator (fun _ => (β : ℝ≥0∞) ^ 2) d ∂(p : Measure D) :=
          lintegral_mono (h1 i)
      _ = (β : ℝ≥0∞) ^ 2 * (p : Measure D) {πs i} := by
          rw [lintegral_indicator (measurableSet_singleton _), setLIntegral_const]
      _ ≤ (β : ℝ≥0∞) ^ 2 * (N : ℝ≥0∞)⁻¹ := by gcongr
      _ = ENNReal.ofReal ((β : ℝ) ^ 2 / N) := by
          rw [ENNReal.ofReal_div_of_pos hNpos, div_eq_mul_inv]
          congr 1
          · rw [ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
          · simp
      _ ≤ ENNReal.ofReal (ε ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          have hs : Real.sqrt N > 0 := Real.sqrt_pos.2 hNpos
          have hβ : (β : ℝ) ≤ ε * Real.sqrt N := by
            rwa [div_le_iff₀ hs] at hε
          have hε0 : 0 ≤ ε := le_trans (div_nonneg (NNReal.coe_nonneg _) hs.le) hε
          have hsq : ((β : ℝ)) ^ 2 ≤ ε ^ 2 * N := by
            have := pow_le_pow_left₀ (NNReal.coe_nonneg β) hβ 2
            rwa [mul_pow, Real.sq_sqrt hNpos.le] at this
          rw [div_le_iff₀ hNpos]; exact hsq
  refine le_trans ?_ (le_iSup₂_of_le (Mi i) (hMi i) (le_iSup_of_le hfeas le_rfl))
  calc (α : ℝ≥0∞) / 2 ≤ (α : ℝ≥0∞) * (p : Measure D) ({πs i}ᶜ) := by
        rw [prob_compl_eq_one_sub (measurableSet_singleton _)]
        have h12 : (N : ℝ≥0∞)⁻¹ ≤ 2⁻¹ := by
          rw [ENNReal.inv_le_inv]; exact_mod_cast hN
        have : (2 : ℝ≥0∞)⁻¹ ≤ 1 - (p : Measure D) {πs i} := by
          have hp : (p : Measure D) {πs i} ≤ 2⁻¹ := hi.trans h12
          calc (2 : ℝ≥0∞)⁻¹ = 1 - 2⁻¹ := by rw [ENNReal.one_sub_inv_two]
            _ ≤ 1 - (p : Measure D) {πs i} := tsub_le_tsub_left hp 1
        rw [div_eq_mul_inv]; gcongr
    _ = ∫⁻ d, ({πs i}ᶜ : Set D).indicator (fun _ => (α : ℝ≥0∞)) d ∂(p : Measure D) := by
        rw [lintegral_indicator (measurableSet_singleton _).compl, setLIntegral_const]
    _ ≤ ∫⁻ d, FoundationsRL.DECLowerExamples.suboptGap (Mi i) d ∂(p : Measure D) :=
        lintegral_mono (h2 i)
