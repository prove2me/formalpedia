-- Prove2me | solution 1 for LevyExtrema.SBA.stickRem_moment
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:56:18.321873+00:00
-- url     : https://prove2.me/submissions/95a4882b-c7c8-4c1f-801a-0ff1737f8b05

import Mathlib
import Definitions.hex_d5.hex_ea.Def_LevyExtrema_SBA_StickBreaking

open MeasureTheory ProbabilityTheory
open scoped NNReal

open LevyExtrema.SBA in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V : ℕ → Ω → ℝ) (hV : IsUniformSticks P V) (T : ℝ≥0) (p : ℝ) (hp : 0 < p) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (stickRem T V n ω ^ p) ∂P
      = ENNReal.ofReal ((T : ℝ) ^ p * (1 + p) ^ (-(n : ℝ))) := by
  obtain ⟨hVm, hInd, hLaw⟩ := hV
  set W : ℕ → Ω → ℝ := fun k ω => 1 - V k ω with hW
  have hWm : ∀ k, Measurable (W k) := fun k => measurable_const.sub (hVm k)
  have hWind : iIndepFun W P := hInd.comp (fun _ x => 1 - x) (fun _ => measurable_const.sub measurable_id)
  have hVae : ∀ k, ∀ᵐ ω ∂P, V k ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro k
    have : ∀ᵐ x ∂(P.map (V k)), x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [hLaw k]; exact ae_restrict_mem measurableSet_Icc
    exact ae_of_ae_map (hVm k).aemeasurable this
  have hW0 : ∀ k, ∀ᵐ ω ∂P, 0 ≤ W k ω := fun k => (hVae k).mono fun ω h => by
    simp only [hW]; linarith [h.2]
  set Q : ℕ → Ω → ℝ := fun n => ∏ j ∈ Finset.range n, W j with hQ
  have hQm : ∀ n, Measurable (Q n) := by
    intro n
    have h := Finset.measurable_prod (Finset.range n) (fun j _ => hWm j)
    have e : Q n = fun a => ∏ j ∈ Finset.range n, W j a := by
      funext a; simp only [hQ, Finset.prod_apply]
    rw [e]; exact h
  have hQ0 : ∀ n, ∀ᵐ ω ∂P, 0 ≤ Q n ω := by
    intro n
    have : ∀ᵐ ω ∂P, ∀ k, 0 ≤ W k ω := ae_all_iff.mpr hW0
    filter_upwards [this] with ω hω
    simp only [hQ, Finset.prod_apply]
    exact Finset.prod_nonneg (fun j _ => hω j)
  have hL : ∀ n ω, stickRem T V n ω = (T : ℝ) * Q n ω := by
    intro n ω
    induction n with
    | zero => simp [stickRem, hQ]
    | succ n ih =>
      simp only [stickRem, ih, hQ, Finset.prod_apply, Finset.prod_range_succ, hW]; ring
  -- one-step moment of W
  have hWmom : ∀ k, ∫⁻ ω, ENNReal.ofReal (W k ω ^ p) ∂P = ENNReal.ofReal ((1 + p)⁻¹) := by
    intro k
    have hmeas : Measurable (fun x : ℝ => ENNReal.ofReal ((1 - x) ^ p)) := by
      exact ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).pow_const p)
    calc ∫⁻ ω, ENNReal.ofReal (W k ω ^ p) ∂P
        = ∫⁻ x, ENNReal.ofReal ((1 - x) ^ p) ∂(P.map (V k)) := by
          rw [lintegral_map hmeas (hVm k)]
      _ = ∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((1 - x) ^ p) := by rw [hLaw k]
      _ = ENNReal.ofReal (∫ x in Set.Icc (0 : ℝ) 1, (1 - x) ^ p) := by
          rw [ofReal_integral_eq_lintegral_ofReal]
          · exact Continuous.integrableOn_Icc
              ((continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr hp.le))
          · exact ae_restrict_of_forall_mem measurableSet_Icc (fun x hx =>
              Real.rpow_nonneg (by linarith [hx.2]) p)
      _ = ENNReal.ofReal ((1 + p)⁻¹) := by
          congr 1
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
            intervalIntegral.integral_comp_sub_left (fun x => x ^ p), sub_self, sub_zero,
            integral_rpow (Or.inl (by linarith))]
          simp [Real.zero_rpow (by linarith : p + 1 ≠ 0)]
          rw [add_comm]
  -- moment of Q
  have hQmom : ∀ n, ∫⁻ ω, ENNReal.ofReal (Q n ω ^ p) ∂P = ENNReal.ofReal ((1 + p) ^ (-(n : ℝ))) := by
    intro n
    induction n with
    | zero => simp [hQ]
    | succ n ih =>
      have hind : IndepFun (Q n) (W n) P := by
        have := hWind.indepFun_finsetProd_of_notMem hWm (s := Finset.range n) (i := n)
          (by simp)
        simpa [hQ] using this
      have hcomp := hind.comp (φ := fun x : ℝ => ENNReal.ofReal (x ^ p))
        (ψ := fun x : ℝ => ENNReal.ofReal (x ^ p))
        (ENNReal.measurable_ofReal.comp (measurable_id.pow_const p))
        (ENNReal.measurable_ofReal.comp (measurable_id.pow_const p))
      have heq : (fun ω => ENNReal.ofReal (Q (n + 1) ω ^ p)) =ᵐ[P]
          ((fun x : ℝ => ENNReal.ofReal (x ^ p)) ∘ Q n) * ((fun x : ℝ => ENNReal.ofReal (x ^ p)) ∘ W n) := by
        filter_upwards [hQ0 n, hW0 n] with ω h1 h2
        simp only [Pi.mul_apply, Function.comp, hQ, Finset.prod_range_succ, Finset.prod_apply]
        rw [Real.mul_rpow (by simpa [hQ, Finset.prod_apply] using h1) h2,
          ENNReal.ofReal_mul (Real.rpow_nonneg (by simpa [hQ, Finset.prod_apply] using h1) p)]
      have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
        (f := (fun x : ℝ => ENNReal.ofReal (x ^ p)) ∘ Q n)
        (g := (fun x : ℝ => ENNReal.ofReal (x ^ p)) ∘ W n)
        ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const p)).comp (hQm n))
        ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const p)).comp (hWm n)) hcomp
      rw [lintegral_congr_ae heq, hmul]
      simp only [Function.comp]
      rw [ih, hWmom n, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      push_cast
      rw [neg_add, Real.rpow_add (by linarith), Real.rpow_neg_one]
  -- assemble
  have hfinal : (fun ω => ENNReal.ofReal (stickRem T V n ω ^ p)) =ᵐ[P]
      fun ω => ENNReal.ofReal ((T : ℝ) ^ p) * ENNReal.ofReal (Q n ω ^ p) := by
    filter_upwards [hQ0 n] with ω h
    rw [hL, Real.mul_rpow (NNReal.coe_nonneg T) h, ENNReal.ofReal_mul (by positivity)]
  have hmQ : Measurable (fun ω => ENNReal.ofReal (Q n ω ^ p)) :=
    ENNReal.measurable_ofReal.comp ((hQm n).pow_const p)
  rw [lintegral_congr_ae hfinal, lintegral_const_mul _ hmQ, hQmom n,
    ← ENNReal.ofReal_mul (by positivity)]
