-- Prove2me | solution 1 for BOLDSelect.Balance.pics_rate_general
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T13:51:16.109494+00:00
-- url     : https://prove2.me/submissions/498308f8-3b76-4eec-aa0e-ca333a23b231

import Theorems.hex_c2.hex_56.Thm_BOLDSelect_Balance_pairwise_exact_rate_legendre
import Theorems.hex_f3.hex_ab.Thm_BOLDSelect_Balance_pics_rate_eq_min_pairwise

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

lemma pg_rate_of_bounds {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (S : ℕ → Set Ω) (Γ : ℝ)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (-(n * (Γ + η)))) ≤ P (S n) ∧
        P (S n) ≤ ENNReal.ofReal (Real.exp (-(n * (Γ - η))))) :
    Tendsto (fun n : ℕ => -Real.log (P.real (S n)) / n) atTop (𝓝 Γ) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [h ((Γ - a) / 2) (by linarith), eventually_gt_atTop 0] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hlo : Real.exp (-(n * (Γ + (Γ - a) / 2))) ≤ P.real (S n) :=
      (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hn.1
    have hhi : P.real (S n) ≤ Real.exp (-(n * (Γ - (Γ - a) / 2))) :=
      ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hn.2
    have hpos : 0 < P.real (S n) := lt_of_lt_of_le (Real.exp_pos _) hlo
    have hlog := Real.log_le_log hpos hhi
    rw [Real.log_exp] at hlog
    rw [lt_div_iff₀ hn']
    nlinarith
  · intro b hb
    filter_upwards [h ((b - Γ) / 2) (by linarith), eventually_gt_atTop 0] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hlo : Real.exp (-(n * (Γ + (b - Γ) / 2))) ≤ P.real (S n) :=
      (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hn.1
    have hlog := Real.log_le_log (Real.exp_pos _) hlo
    rw [Real.log_exp] at hlog
    rw [div_lt_iff₀ hn']
    nlinarith

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (xstar : Fin M) (hne : ∃ x, x ≠ xstar)
    (hnd : ∀ x, ∀ c : ℝ, F x {c}ᶜ ≠ 0)
    (N : Fin M → ℕ → ℕ) (α : Fin M → ℝ) (hα : ∀ x, 0 < α x)
    (hN : ∀ x, Tendsto (fun n : ℕ => (N x n : ℝ) / n) atTop (𝓝 (α x)))
    (lstar l u : Fin M → ℝ)
    (hlstar : ∀ x, x ≠ xstar → lstar x ∈ interior (integrableExpSet id (F xstar)))
    (hl : ∀ x, x ≠ xstar → l x ∈ interior (integrableExpSet id (F x)))
    (hustar : ∀ x, x ≠ xstar → deriv (cgf id (F xstar)) (lstar x) = u x)
    (hu : ∀ x, x ≠ xstar → deriv (cgf id (F x)) (l x) = u x)
    (hbal : ∀ x, x ≠ xstar → α xstar * lstar x + α x * l x = 0)
    (hl0 : ∀ x, x ≠ xstar → 0 ≤ l x) :
    Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
        (∑ k ∈ Finset.range (N xstar n), W xstar k ω) / N xstar n ≤
          (∑ k ∈ Finset.range (N x n), W x k ω) / N x n}) / n) atTop
      (𝓝 (⨅ x : {x : Fin M // x ≠ xstar},
        (α xstar * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF (F xstar) id) (u x)).toReal +
        α x * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF (F x) id) (u x)).toReal))) := by
  obtain ⟨x0, hx0⟩ := hne
  haveI : Nonempty {x : Fin M // x ≠ xstar} := ⟨⟨x0, hx0⟩⟩
  set S : Fin M → ℕ → Set Ω := fun x n => {ω |
    (∑ k ∈ Finset.range (N xstar n), W xstar k ω) / N xstar n ≤
      (∑ k ∈ Finset.range (N x n), W x k ω) / N x n} with hS
  have hrate : ∀ x : {x : Fin M // x ≠ xstar}, ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (-(n * ((α xstar * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF (F xstar) id) (u x)).toReal +
        α x * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF (F x) id) (u x)).toReal) + η)))) ≤
          P (S x n) ∧
        P (S x n) ≤ ENNReal.ofReal (Real.exp (-(n * ((α xstar *
          (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF (F xstar) id) (u x)).toReal +
        α x * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF (F x) id) (u x)).toReal) - η)))) := by
    intro x η hη
    have h := pairwise_exact_rate_legendre P F W hW xstar x (Ne.symm x.2) (hnd xstar) (hnd x)
      (lstar x) (l x) (u x) (hlstar x x.2) (hl x x.2) (hustar x x.2) (hu x x.2)
      (α xstar) (α x) (hα xstar) (hα x) (hbal x x.2) (hl0 x x.2) (N xstar) (N x)
      (hN xstar) (hN x) η hη
    filter_upwards [h] with n hn
    simp only [hS]
    refine ⟨le_trans (le_of_eq ?_) hn.1, le_trans hn.2 (le_of_eq ?_)⟩ <;> ring_nf
  refine pics_rate_eq_min_pairwise (fun (x : {x : Fin M // x ≠ xstar}) n => P.real (S x n))
    (fun n => P.real {ω | ∃ x, x ≠ xstar ∧
        (∑ k ∈ Finset.range (N xstar n), W xstar k ω) / N xstar n ≤
          (∑ k ∈ Finset.range (N x n), W x k ω) / N x n}) _ ?_ ?_ ?_ ?_
  · intro x
    filter_upwards [hrate x 1 one_pos] with n hn
    have hlo := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hn.1
    exact lt_of_lt_of_le (Real.exp_pos _) hlo
  · intro x
    exact Eventually.of_forall fun n => measureReal_mono fun ω hω => ⟨x.1, x.2, hω⟩
  · refine Eventually.of_forall fun n => ?_
    have hsub : {ω | ∃ x, x ≠ xstar ∧
        (∑ k ∈ Finset.range (N xstar n), W xstar k ω) / N xstar n ≤
          (∑ k ∈ Finset.range (N x n), W x k ω) / N x n} ⊆
        ⋃ x : {x : Fin M // x ≠ xstar}, S x n := by
      rintro ω ⟨x, hx, h⟩
      exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, h⟩
    exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
  · intro x
    exact pg_rate_of_bounds P (S x) _ (hrate x)


