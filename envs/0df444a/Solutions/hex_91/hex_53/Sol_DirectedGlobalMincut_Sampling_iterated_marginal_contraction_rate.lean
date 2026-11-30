-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.iterated_marginal_contraction_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:23:39.921057+00:00
-- url     : https://prove2.me/submissions/69dd7ffb-8532-4c20-92aa-21c033044b13

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace IMG

/-- Real-valued expectation of a PMF on a finite type. -/
noncomputable def E {α : Type} [Fintype α] (μ : PMF α) (g : α → ℝ) : ℝ := ∑ a, (μ a).toReal * g a

lemma pmf_sum_toReal {α : Type} [Fintype α] (μ : PMF α) : ∑ a, (μ a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top μ a)]
  have := μ.tsum_coe
  rw [tsum_fintype] at this
  rw [this]; simp

lemma bind_toReal {α : Type} [Fintype α] (μ : PMF α) (κ : α → PMF α) (b : α) :
    ((μ.bind κ) b).toReal = ∑ a, (μ a).toReal * ((κ a) b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl; intro a _; rw [ENNReal.toReal_mul]
  · intro a _; exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

lemma E_bind {α : Type} [Fintype α] (μ : PMF α) (κ : α → PMF α) (g : α → ℝ) :
    E (μ.bind κ) g = ∑ a, (μ a).toReal * E (κ a) g := by
  unfold E
  simp_rw [bind_toReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring

lemma E_pure {α : Type} [Fintype α] (a : α) (g : α → ℝ) : E (PMF.pure a) g = g a := by
  unfold E
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [PMF.pure_apply, hb]
  · simp


end IMG

open IMG in
theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ) (α : ℝ) (hα1 : α ≤ 1)
    (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (1 - α) * incidence T e + α * q e)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) :
    (∀ T ∈ ((fun μ => μ.bind κ)^[t] (PMF.pure T₀)).support, IsTree G r T) ∧
    (∀ e, ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal * incidence T e ≤
      (1 - (1 - α) ^ t) * q e + (1 - α) ^ t * incidence T₀ e) := by
  set μ : ℕ → PMF (Finset (Fin m)) := fun t => (fun μ => μ.bind κ)^[t] (PMF.pure T₀) with hμ
  have hsucc : ∀ t, μ (t + 1) = (μ t).bind κ := by
    intro t; simp only [hμ]; rw [Function.iterate_succ_apply']
  have hzero : μ 0 = PMF.pure T₀ := rfl
  have hsupp : ∀ t, ∀ T ∈ (μ t).support, IsTree G r T := by
    intro t
    induction t with
    | zero => intro T hT; rw [hzero, PMF.support_pure] at hT; rw [hT]; exact hT₀
    | succ t ih =>
      intro T hT
      rw [hsucc, PMF.mem_support_bind_iff] at hT
      obtain ⟨a, ha, hTa⟩ := hT
      exact hκT a (ih a ha) T hTa
  have hmarg : ∀ t e, E (μ t) (fun T => incidence T e) ≤
      (1 - (1 - α) ^ t) * q e + (1 - α) ^ t * incidence T₀ e := by
    intro t e
    induction t with
    | zero => rw [hzero, E_pure]; simp
    | succ t ih =>
      rw [hsucc, E_bind]
      have step : ∑ a, ((μ t) a).toReal * E (κ a) (fun T => incidence T e) ≤
          ∑ a, ((μ t) a).toReal * ((1 - α) * incidence a e + α * q e) := by
        apply Finset.sum_le_sum; intro a _
        by_cases ha : a ∈ (μ t).support
        · exact mul_le_mul_of_nonneg_left (hκE a (hsupp t a ha) e) ENNReal.toReal_nonneg
        · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
      have h2 : ∑ a, ((μ t) a).toReal * ((1 - α) * incidence a e + α * q e) =
          (1 - α) * E (μ t) (fun T => incidence T e) + α * q e := by
        have hs := pmf_sum_toReal (μ t)
        unfold E
        have : ∑ a, ((μ t) a).toReal * ((1 - α) * incidence a e + α * q e) =
            (1 - α) * (∑ a, ((μ t) a).toReal * incidence a e) + (α * q e) * ∑ a, ((μ t) a).toReal := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro a _; ring
        rw [this, hs]; ring
      rw [h2] at step
      have h1α : 0 ≤ 1 - α := by linarith
      calc _ ≤ _ := step
        _ ≤ (1 - α) * ((1 - (1 - α) ^ t) * q e + (1 - α) ^ t * incidence T₀ e) + α * q e := by
          have := mul_le_mul_of_nonneg_left ih h1α; linarith
        _ = _ := by rw [pow_succ]; ring
  exact ⟨hsupp t, fun e => hmarg t e⟩
