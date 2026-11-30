-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.one_respect_all_minimal_cuts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:11:26.354757+00:00
-- url     : https://prove2.me/submissions/30bb73c6-1634-4d01-9423-92a7677e2533

import Mathlib
import Theorems.hex_11.hex_3f.Thm_DirectedGlobalMincut_Sampling_one_respect_exact_guess
import Theorems.hex_93.hex_6d.Thm_DirectedGlobalMincut_Sampling_minimal_rooted_min_cuts_disjoint

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (q : Fin m → ℝ) (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (hq : ∀ S, IsRootedMinimum G w r S → ∑ e ∈ G.enteringArcs S, q e ≤ 1)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) :
    ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal *
      (if ∃ S, IsRootedMinimum G w r S ∧ (∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S) ∧
          ¬ OneRespects G T S then 1 else 0) ≤
      ((n : ℝ) - 1) * ((2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 2)) := by
  set μ := (fun μ => μ.bind κ)^[t] (PMF.pure T₀) with hμ
  set M := Finset.univ.filter (fun S : Finset (Fin n) => IsRootedMinimum G w r S ∧
      ∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S) with hM
  have hMc : M.card ≤ n - 1 := (minimal_rooted_min_cuts_disjoint G r w hw).2
  have hsum : ∑ T, (μ T).toReal = 1 := by
    have h1' : ∑ T, μ T = 1 := by
      rw [← tsum_fintype (L := SummationFilter.unconditional _)]; exact PMF.tsum_coe μ
    rw [← ENNReal.toReal_sum (fun T _ => PMF.apply_ne_top μ T), h1', ENNReal.toReal_one]
  have hfail : ∀ S ∈ M, ∑ T, (μ T).toReal * (if ¬ OneRespects G T S then 1 else 0) ≤
      (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 2) := by
    intro S hS
    have hS' := (Finset.mem_filter.1 hS).2
    have h := one_respect_exact_guess G r q κ hκT hκE T₀ hT₀ t S hS'.1.1 (hq S hS'.1)
    have hsplit : ∑ T, (μ T).toReal * (if ¬ OneRespects G T S then 1 else 0) +
        ∑ T, (μ T).toReal * (if OneRespects G T S then 1 else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      refine Eq.trans (Finset.sum_congr rfl fun T _ => ?_) hsum
      by_cases hT : OneRespects G T S <;> simp [hT]
    linarith
  calc ∑ T, (μ T).toReal *
        (if ∃ S, IsRootedMinimum G w r S ∧ (∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S) ∧
          ¬ OneRespects G T S then 1 else 0)
      ≤ ∑ T, (μ T).toReal * ∑ S ∈ M, (if ¬ OneRespects G T S then 1 else 0) := by
        apply Finset.sum_le_sum; intro T _
        apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
        split_ifs with hex
        · obtain ⟨S, h1, h2, h3⟩ := hex
          have hSM : S ∈ M := Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩
          calc (1 : ℝ) = (if ¬ OneRespects G T S then 1 else 0) := by simp [h3]
            _ ≤ ∑ S ∈ M, (if ¬ OneRespects G T S then 1 else 0) :=
              Finset.single_le_sum (f := fun S => (if ¬ OneRespects G T S then (1 : ℝ) else 0))
                (fun S _ => by split_ifs <;> norm_num) hSM
        · exact Finset.sum_nonneg fun S _ => by split_ifs <;> norm_num
    _ = ∑ S ∈ M, ∑ T, (μ T).toReal * (if ¬ OneRespects G T S then 1 else 0) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ ∑ S ∈ M, (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 2) := Finset.sum_le_sum hfail
    _ = (M.card : ℝ) * ((2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n : ℝ) - 1) * ((2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 2)) := by
        rcases Nat.lt_or_ge n 2 with hn | hn
        · -- n ≤ 1: M must be empty (no rooted cuts)
          have hM0 : M.card = 0 := by omega
          rw [hM0, Nat.cast_zero, zero_mul]
          have : (n : ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
          have h0 : 1 ≤ n := Fin.pos r
          have : (n : ℝ) = 1 := by exact_mod_cast (by omega : n = 1)
          rw [this]; ring_nf; rfl
        · apply mul_le_mul_of_nonneg_right
          · have : ((M.card : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hMc
            rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
          · have : (2 : ℝ) ≤ n := by exact_mod_cast hn
            have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ t := by positivity
            nlinarith
