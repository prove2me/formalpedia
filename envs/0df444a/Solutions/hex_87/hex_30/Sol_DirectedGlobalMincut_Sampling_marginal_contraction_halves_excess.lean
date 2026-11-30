-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.marginal_contraction_halves_excess
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:43:29.89711+00:00
-- url     : https://prove2.me/submissions/f8f45a0a-8aa4-48c4-a2ec-9b7d492edb3e

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace EHV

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

theorem halving {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ)
    (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (μ : PMF (Finset (Fin m))) (hμ : ∀ T ∈ μ.support, IsTree G r T)
    (ε : Fin m → ℝ) (hμE : ∀ e, ∑ T, (μ T).toReal * incidence T e ≤ q e + ε e) :
    (∀ T ∈ (μ.bind κ).support, IsTree G r T) ∧
    ∀ e, ∑ T, ((μ.bind κ) T).toReal * incidence T e ≤ q e + ε e / 2 := by
  refine ⟨?_, fun e => ?_⟩
  · intro T' hT'
    rw [PMF.mem_support_bind_iff] at hT'
    obtain ⟨T, hT, hT'⟩ := hT'
    exact hκT T (hμ T hT) T' hT'
  · have h1 : ∑ T, ((μ.bind κ) T).toReal * incidence T e =
        ∑ T, (μ T).toReal * ∑ T', ((κ T) T').toReal * incidence T' e :=
      E_bind μ κ (fun T => incidence T e)
    rw [h1]
    have h2 : ∀ T, (μ T).toReal * ∑ T', ((κ T) T').toReal * incidence T' e ≤
        (μ T).toReal * ((incidence T e + q e) / 2) := by
      intro T
      by_cases hT : T ∈ μ.support
      · exact mul_le_mul_of_nonneg_left (hκE T (hμ T hT) e) ENNReal.toReal_nonneg
      · rw [PMF.mem_support_iff, not_not] at hT
        simp [hT]
    calc ∑ T, (μ T).toReal * ∑ T', ((κ T) T').toReal * incidence T' e
        ≤ ∑ T, (μ T).toReal * ((incidence T e + q e) / 2) := Finset.sum_le_sum (fun T _ => h2 T)
      _ = ((∑ T, (μ T).toReal * incidence T e) + q e * ∑ T, (μ T).toReal) / 2 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
          apply Finset.sum_congr rfl; intro T _; ring
      _ ≤ q e + ε e / 2 := by
          rw [pmf_sum_toReal]
          linarith [hμE e]

end EHV

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ)
    (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (μ : PMF (Finset (Fin m))) (hμ : ∀ T ∈ μ.support, IsTree G r T)
    (ε : Fin m → ℝ) (hμE : ∀ e, ∑ T, (μ T).toReal * incidence T e ≤ q e + ε e) :
    (∀ T ∈ (μ.bind κ).support, IsTree G r T) ∧
    ∀ e, ∑ T, ((μ.bind κ) T).toReal * incidence T e ≤ q e + ε e / 2 :=
  EHV.halving G r q κ hκT hκE μ hμ ε hμE
