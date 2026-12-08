-- Prove2me | solution 1 for BOLDSelect.Balance.poisson_pics_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T14:05:02.190557+00:00
-- url     : https://prove2.me/submissions/8f4793ef-78d7-460b-bc22-90324b9a8042

import Theorems.hex_99.hex_62.Thm_BOLDSelect_Balance_pics_rate_general
import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

lemma px_hasSum (r : ℝ≥0) (γ : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-r) * (r * Real.exp γ) ^ n / (n.factorial : ℝ))
      (Real.exp (-r) * Real.exp (r * Real.exp γ)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * Real.exp γ)).mul_left (Real.exp (-r))
  rw [← Real.exp_eq_exp_ℝ] at h
  simpa only [mul_div_assoc] using h

lemma px_lintegral (r : ℝ≥0) (γ : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (γ * x)) ∂((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) =
      ENNReal.ofReal (Real.exp ((r : ℝ) * (Real.exp γ - 1))) := by
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  unfold poissonMeasure
  rw [lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac]
  have hterm : ∀ n : ℕ, ENNReal.ofReal (Real.exp (-r) * r ^ n / (n.factorial : ℝ)) *
      ENNReal.ofReal (Real.exp (γ * n)) =
      ENNReal.ofReal (Real.exp (-r) * (r * Real.exp γ) ^ n / (n.factorial : ℝ)) := by
    intro n
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow, ← Real.exp_nat_mul, mul_comm (n : ℝ) γ]
    ring
  simp only [smul_eq_mul] at hterm ⊢
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (px_hasSum r γ).summable,
    (px_hasSum r γ).tsum_eq, ← Real.exp_add]
  congr 2; ring

lemma px_int (r : ℝ≥0) (γ : ℝ) :
    Integrable (fun w => Real.exp (γ * id w)) ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) := by
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[(poissonMeasure r).map (Nat.cast : ℕ → ℝ)]
      fun t => Real.exp (γ * id t) := Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal hnn).2 ?_⟩
  simp only [id]
  rw [px_lintegral]; exact ENNReal.ofReal_lt_top

lemma px_cgf (r : ℝ≥0) :
    cgf id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) = fun γ => (r : ℝ) * (Real.exp γ - 1) := by
  funext γ
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[(poissonMeasure r).map (Nat.cast : ℕ → ℝ)]
      fun t => Real.exp (γ * id t) := Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
  have h := ofReal_integral_eq_lintegral_ofReal (px_int r γ) hnn
  simp only [id] at h
  rw [px_lintegral] at h
  have h2 := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun t => (Real.exp_pos _).le)
    (Real.exp_pos _).le).mp h
  simp only [cgf, mgf, id]
  rw [h2, Real.log_exp]

lemma px_deriv (r : ℝ≥0) (γ : ℝ) :
    deriv (cgf id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ))) γ = (r : ℝ) * Real.exp γ := by
  rw [px_cgf r]
  have h := ((Real.hasDerivAt_exp γ).sub_const 1).const_mul (r : ℝ)
  exact h.deriv

lemma px_interior (r : ℝ≥0) :
    interior (integrableExpSet id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ))) = Set.univ := by
  have : integrableExpSet id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) = Set.univ := by
    ext l; simp only [Set.mem_univ, iff_true]; exact px_int r l
  rw [this, interior_univ]

lemma px_nd (r : ℝ≥0) (hr : 0 < r) (c : ℝ) :
    (poissonMeasure r).map (Nat.cast : ℕ → ℝ) {c}ᶜ ≠ 0 := by
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton c).compl]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℝ) ≠ c := by
    by_cases h : c = 0
    · exact ⟨1, by rw [h]; norm_num⟩
    · exact ⟨0, by simpa [eq_comm] using h⟩
  have hsub : ({k} : Set ℕ) ⊆ (Nat.cast : ℕ → ℝ) ⁻¹' {c}ᶜ := by
    intro n hn; simp only [Set.mem_singleton_iff] at hn; subst hn; simpa using hk
  intro h0
  have := measure_mono_null hsub h0
  rw [poissonMeasure_singleton] at this
  have hpos : 0 < Real.exp (-r) * r ^ k / (k.factorial : ℝ) := by
    have : (0 : ℝ) < r := by exact_mod_cast hr
    positivity
  exact (ENNReal.ofReal_pos.mpr hpos).ne' this

lemma px_tilt (lam u : ℝ) (hlam : 0 < lam) (hu : 0 < u) :
    deriv (cgf id ((poissonMeasure lam.toNNReal).map (Nat.cast : ℕ → ℝ))) (Real.log (u / lam)) = u := by
  rw [px_deriv, Real.coe_toNNReal _ hlam.le, Real.exp_log (div_pos hu hlam)]
  field_simp

lemma px_legendre (lam u : ℝ) (hlam : 0 < lam) (hu : 0 < u) :
    (BellWilliams2001.ThresholdPolicy.legendre
      (BellWilliams2001.ThresholdPolicy.logMGF
        ((poissonMeasure lam.toNNReal).map (Nat.cast : ℕ → ℝ)) id) u).toReal =
      u * Real.log (u / lam) - u + lam := by
  let Fam : Fin 1 → ℝ → Measure ℝ := fun _ θ =>
    if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ
  have h := rateI_poisson Fam (fun _ _ => rfl) 0 u lam hlam
  rw [if_pos hu] at h
  have hF : Fam 0 lam = (poissonMeasure lam.toNNReal).map (Nat.cast : ℕ → ℝ) := by
    simp only [Fam, if_pos hlam]
  unfold rateI at h
  rw [hF] at h
  rw [h, EReal.toReal_coe]

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (lam : Fin M → ℝ) (hlam : ∀ x, 0 < lam x)
    (hF : ∀ x, F x = (poissonMeasure (lam x).toNNReal).map (Nat.cast : ℕ → ℝ))
    (xstar : Fin M) (hne : ∃ x, x ≠ xstar) (hbest : ∀ x, x ≠ xstar → lam x ≤ lam xstar)
    (N : Fin M → ℕ → ℕ) (α : Fin M → ℝ) (hα : ∀ x, 0 < α x)
    (hN : ∀ x, Tendsto (fun n : ℕ => (N x n : ℝ) / n) atTop (𝓝 (α x)))
    (u : Fin M → ℝ) (hu : ∀ x, 0 < u x)
    (hroot : ∀ x, x ≠ xstar → (α xstar + α x) * Real.log (u x) =
      α xstar * Real.log (lam xstar) + α x * Real.log (lam x)) :
    Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
        (∑ k ∈ Finset.range (N xstar n), W xstar k ω) / N xstar n ≤
          (∑ k ∈ Finset.range (N x n), W x k ω) / N x n}) / n) atTop
      (𝓝 (⨅ x : {x : Fin M // x ≠ xstar},
        (α xstar * (u x * Real.log (u x / lam xstar) - u x + lam xstar) +
          α x * (u x * Real.log (u x / lam x) - u x + lam x)))) := by
  have hl0 : ∀ x, x ≠ xstar → 0 ≤ Real.log (u x / lam x) := by
    intro x hx
    rw [Real.log_div (hu x).ne' (hlam x).ne', sub_nonneg]
    have hl : Real.log (lam x) ≤ Real.log (lam xstar) := Real.log_le_log (hlam x) (hbest x hx)
    have : (α xstar + α x) * Real.log (lam x) ≤ (α xstar + α x) * Real.log (u x) := by
      rw [hroot x hx]; nlinarith [hα xstar]
    exact le_of_mul_le_mul_left this (by linarith [hα xstar, hα x])
  have h := pics_rate_general P F W hW xstar hne
    (fun x => by rw [hF x]; exact px_nd _ (Real.toNNReal_pos.mpr (hlam x))) N α hα hN
    (fun x => Real.log (u x / lam xstar)) (fun x => Real.log (u x / lam x)) u
    (fun x _ => by rw [hF xstar, px_interior]; trivial)
    (fun x _ => by rw [hF x, px_interior]; trivial)
    (fun x _ => by rw [hF xstar]; exact px_tilt (lam xstar) (u x) (hlam xstar) (hu x))
    (fun x _ => by rw [hF x]; exact px_tilt (lam x) (u x) (hlam x) (hu x))
    (fun x hx => by
      rw [Real.log_div (hu x).ne' (hlam xstar).ne', Real.log_div (hu x).ne' (hlam x).ne']
      linarith [hroot x hx]) hl0
  convert h using 3
  funext x
  rw [hF xstar, hF x, px_legendre (lam xstar) (u x) (hlam xstar) (hu x),
    px_legendre (lam x) (u x) (hlam x) (hu x)]


