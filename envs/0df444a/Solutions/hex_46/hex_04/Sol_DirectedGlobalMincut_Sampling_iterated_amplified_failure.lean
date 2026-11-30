-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.iterated_amplified_failure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:07:05.455132+00:00
-- url     : https://prove2.me/submissions/ec2ee12f-db9b-4afc-8111-c364e206ef73

import Mathlib
import Theorems.hex_e0.hex_02.Thm_DirectedGlobalMincut_Sampling_iterated_one_respect_lower_bound

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

lemma IAF.rep_exact {α : Type} [Fintype α] (μ : PMF α) (bad : α → Prop) (R : ℕ) :
    ∑ x : Fin R → α, (∏ i, (μ (x i)).toReal) * (if ∀ i, bad (x i) then 1 else 0) =
      (∑ a, (μ a).toReal * (if bad a then 1 else 0)) ^ R := by
  rw [← Fin.prod_const, Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.prod_mul_distrib]
  congr 1
  by_cases h : ∀ i, bad (x i)
  · rw [if_pos h]; exact (Finset.prod_eq_one (fun i _ => by simp [h i])).symm
  · rw [if_neg h]; push Not at h
    obtain ⟨i, hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

lemma IAF.prob_compl {α : Type} [Fintype α] (μ : PMF α) (good : α → Prop) :
    ∑ a, (μ a).toReal * (if ¬ good a then 1 else 0) =
      1 - ∑ a, (μ a).toReal * (if good a then 1 else 0) := by
  have h1 : ∑ a, (μ a).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top μ a)]
    simp [PMF.tsum_coe μ ▸ (tsum_fintype (fun a => μ a)).symm]
  have : ∀ a, (μ a).toReal * (if ¬ good a then 1 else 0) =
      (μ a).toReal - (μ a).toReal * (if good a then 1 else 0) := by
    intro a; by_cases h : good a <;> simp [h]
  simp_rw [this, Finset.sum_sub_distrib, h1]

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ) (hq : ∀ e, 0 ≤ q e)
    (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) (S : Finset (Fin n))
    (hS : IsRootedCut r S) (R : ℕ) :
    ∑ x : Fin R → Finset (Fin m),
        (∏ i, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) (x i)).toReal) *
          (if ∀ i, ¬ OneRespects G (x i) S then 1 else 0) ≤
      (∑ e ∈ G.enteringArcs S, q e + (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1) - 1) ^ R := by
  set μ := (fun μ => μ.bind κ)^[t] (PMF.pure T₀) with hμ
  have hrep := IAF.rep_exact μ (fun T => ¬ OneRespects G T S) R
  have hcomp := IAF.prob_compl μ (fun T => OneRespects G T S)
  refine le_trans (le_of_eq ((by convert hrep) :
    _ = (∑ a, (μ a).toReal * (if ¬ OneRespects G a S then 1 else 0)) ^ R)) ?_
  rw [hcomp]
  have h := iterated_one_respect_lower_bound G r q hq κ hκT hκE T₀ hT₀ t S hS
  have hp1 : ∑ a, (μ a).toReal * (if OneRespects G a S then 1 else 0) ≤ 1 := by
    have := IAF.prob_compl μ (fun T => OneRespects G T S)
    have h0 : 0 ≤ ∑ a, (μ a).toReal * (if ¬ OneRespects G a S then 1 else 0) :=
      Finset.sum_nonneg (fun a _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
    linarith
  exact pow_le_pow_left₀ (by linarith) (by linarith) R
