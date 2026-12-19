-- Prove2me | solution 1 for BoundedRandDistortion.lemma_7_4_pruning_survivor
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T13:09:23.10107+00:00
-- url     : https://prove2.me/submissions/98dd69be-6192-47a2-b1b3-47f4bfd6cb17

import Definitions.hex_cf.hex_94.Def_BoundedRandDistortion_IsStronglyConsistent
import Definitions.hex_29.hex_5a.Def_BoundedRandDistortion_IsRepApxPrunedLottery
import Theorems.hex_df.hex_9c.Thm_BoundedRandDistortion_fact_2_7_star

open BoundedRandDistortion MeasureTheory

private theorem frac_compl {V : Type*} [Fintype V] [Nonempty V] (P : V → Prop) :
    1 - voterFrac V P = voterFrac V (fun v => ¬ P v) := by
  classical
  unfold voterFrac
  rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff (by positivity), one_mul, add_comm]
  have h := @Finset.card_filter_add_card_filter_not V Finset.univ P
    (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _)
  rw [Finset.card_univ] at h
  exact_mod_cast h.symm

private theorem mean_tail {V : Type*} [Fintype V] (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) :
    (∫ t in Set.Ioi (0 : ℝ), voterFrac V (fun v => t < f v)) =
      (∑ v, f v) / Fintype.card V := by
  classical
  let g (v : V) := (Set.Ioo 0 (f v)).indicator (fun _ => (1 : ℝ))
  have hg (v : V) : Integrable (g v) := by
    exact (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const (by simp [Real.volume_Ioo]))
  have hF : (Set.Ioi (0:ℝ)).indicator (fun t => voterFrac V (fun v => t < f v)) =
      fun t => (∑ v, g v t) / Fintype.card V := by
    funext t
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht), voterFrac]
      have hs : (∑ v, g v t) = ((Finset.univ.filter (fun v => t < f v)).card : ℝ) := by
        simpa only [g, Set.indicator, Set.mem_Ioo, ht, true_and] using
          (Finset.sum_boole (R := ℝ) (fun v => t < f v) Finset.univ)
      rw [hs]
    · simp [Set.indicator, ht, g]
  rw [← integral_indicator measurableSet_Ioi, hF, integral_div,
    integral_finsetSum _ (fun i _ => hg i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold g
  rw [integral_indicator measurableSet_Ioo, setIntegral_const,
    Real.volume_real_Ioo_of_le (hf i)]
  simp

private theorem min_bounds {V C : Type*} [Fintype V] [Fintype C] (E : Election V C)
    (B : BiasedVector C) (j : C) (v : V) :
    0 ≤ minBelow E B j v ∧ minBelow E B j v ≤ B.x j := by
  classical
  unfold minBelow
  constructor
  · exact (Finset.le_inf'_iff _ _).mpr (fun i _ => B.nonneg i)
  · apply Finset.inf'_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩

private theorem score_identity {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (B : BiasedVector C) :
    Rint E B = 2 * scB E B B.istar := by
  classical
  have hnon (v : V) : 0 ≤ 2 * dStar E B v := by
    unfold dStar
    rw [← mul_assoc, show (2:ℝ) * (1 / 2) = 1 by norm_num, one_mul]
    exact Finset.le_sup'_of_le _ (b := (B.istar, B.istar))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩) (le_of_eq (sub_self _).symm)
  have hi (v : V) : dB E B B.istar v = dStar E B v := by
    obtain ⟨hn, hu⟩ := min_bounds E B B.istar v
    rw [B.zero_at] at hu
    rw [dB, le_antisymm hu hn, add_zero]
  unfold Rint
  calc
    _ = ∫ t in Set.Ioi (0:ℝ), voterFrac V (fun v => t < 2 * dStar E B v) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      rw [rFun, ← fact_2_7_star E B t (Set.mem_Ioi.mp ht).le, frac_compl]
      simp only [not_le]
    _ = _ := by
      rw [mean_tail (fun v => 2 * dStar E B v) hnon, ← Finset.mul_sum, scB, mul_div_assoc]
      simp_rw [hi]

theorem solution {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (B : BiasedVector C) (α β : ℝ) (hα : 0 ≤ α)
    (hβ0 : 1 / 2 < β) (hβ1 : β ≤ 1) (hB : IsStronglyConsistent E B α β)
    (S : Finset C) (hS : IsQuasiKernel (majorityDigraph E β) S) :
    ∃ j ∈ S, scB E B j ≤ (1 + 4 * α) * scB E B B.istar := by
  classical
  have hR : 0 ≤ Rint E B := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t _
    unfold rFun voterFrac
    rw [sub_nonneg, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast Finset.card_le_univ _
  have hex : ∃ j ∈ S, B.x j ≤ 2 * (α * Rint E B) := by
    by_cases h : B.istar ∈ S
    · exact ⟨B.istar, h, by rw [B.zero_at]; positivity⟩
    obtain ⟨j, hj, hpath⟩ := hS.2 B.istar h
    refine ⟨j, hj, ?_⟩
    rcases hpath with he | ⟨w, hjw, hwi⟩
    · linarith [hB j B.istar he.2, B.zero_at, mul_nonneg hα hR]
    · linarith [hB j w hjw.2, hB w B.istar hwi.2, B.zero_at]
  obtain ⟨j, hj, hb⟩ := hex
  refine ⟨j, hj, ?_⟩
  have hh : scB E B j ≤ scB E B B.istar + B.x j := by
    have hcard : 0 < (Fintype.card V : ℝ) := by positivity
    unfold scB
    rw [div_le_iff₀ hcard, add_mul, div_mul_cancel₀ _ hcard.ne']
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ =>
      (show dB E B j v ≤ dB E B B.istar v + B.x j by
        unfold dB
        linarith [(min_bounds E B j v).2, (min_bounds E B B.istar v).1]))
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm (B.x j)] using hsum
  rw [score_identity] at hb
  linarith
