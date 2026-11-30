-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.one_respect_family_union_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:00:41.272173+00:00
-- url     : https://prove2.me/submissions/7479e604-1782-4e75-a870-db15bb1a6914

import Mathlib
import Theorems.hex_11.hex_3f.Thm_DirectedGlobalMincut_Sampling_one_respect_exact_guess

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n)
    (q : Fin m → ℝ) (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ)
    (F : Finset (Finset (Fin n)))
    (hF : ∀ S ∈ F, IsRootedCut r S ∧ ∑ e ∈ G.enteringArcs S, q e ≤ 1) :
    ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal *
      (if ∃ S ∈ F, ¬ OneRespects G T S then 1 else 0) ≤
      (F.card : ℝ) * ((2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 2)) := by
  set μ := (fun μ => μ.bind κ)^[t] (PMF.pure T₀) with hμ
  have hsum : ∑ T, (μ T).toReal = 1 := by
    have h1' : ∑ T, μ T = 1 := by
      rw [← tsum_fintype (L := SummationFilter.unconditional _)]; exact PMF.tsum_coe μ
    rw [← ENNReal.toReal_sum (fun T _ => PMF.apply_ne_top μ T), h1', ENNReal.toReal_one]
  have hfail : ∀ S ∈ F, ∑ T, (μ T).toReal * (if ¬ OneRespects G T S then 1 else 0) ≤
      (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 2) := by
    intro S hS
    have h := one_respect_exact_guess G r q κ hκT hκE T₀ hT₀ t S (hF S hS).1 (hF S hS).2
    have hsplit : ∑ T, (μ T).toReal * (if ¬ OneRespects G T S then 1 else 0) +
        ∑ T, (μ T).toReal * (if OneRespects G T S then 1 else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      refine Eq.trans (Finset.sum_congr rfl fun T _ => ?_) hsum
      by_cases hT : OneRespects G T S <;> simp [hT]
    linarith
  calc ∑ T, (μ T).toReal * (if ∃ S ∈ F, ¬ OneRespects G T S then 1 else 0)
      ≤ ∑ T, (μ T).toReal * ∑ S ∈ F, (if ¬ OneRespects G T S then 1 else 0) := by
        apply Finset.sum_le_sum; intro T _
        apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
        split_ifs with hex
        · obtain ⟨S, hSF, h3⟩ := hex
          calc (1 : ℝ) = (if ¬ OneRespects G T S then 1 else 0) := by simp [h3]
            _ ≤ ∑ S ∈ F, (if ¬ OneRespects G T S then 1 else 0) :=
              Finset.single_le_sum (f := fun S => (if ¬ OneRespects G T S then (1 : ℝ) else 0))
                (fun S _ => by split_ifs <;> norm_num) hSF
        · exact Finset.sum_nonneg fun S _ => by split_ifs <;> norm_num
    _ = ∑ S ∈ F, ∑ T, (μ T).toReal * (if ¬ OneRespects G T S then 1 else 0) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ ∑ S ∈ F, (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 2) := Finset.sum_le_sum hfail
    _ = (F.card : ℝ) * ((2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
