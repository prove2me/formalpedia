-- Prove2me | solution 1 for ReputationExit.footnote_22_limit_value_increasing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:06:46.212481+00:00
-- url     : https://prove2.me/submissions/11d094d0-4ea7-4bb1-a333-1ffed86c0043

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv

set_option autoImplicit false



namespace ReputationExit.FN22Aux

open MeasureTheory Set Filter Topology

theorem main (p κ : ℝ → ℝ) (hpc : Continuous p) (hpi : Integrable p) (hp1 : 0 < p 1)
    (hS1 : ∫ θ in Set.Ici (1 : ℝ), p θ < 1) (hκ0 : κ 0 = 0) (hκ : HasDerivAt κ 0 0) :
    HasDerivAt (fun c : ℝ => (∫ θ in Set.Ici (1 / (1 + c)), p θ) * (1 - κ c) /
        (1 - ∫ θ in Set.Ici (1 / (1 + c)), p θ))
      (p 1 / (1 - ∫ θ in Set.Ici (1 : ℝ), p θ) ^ 2) 0 ∧
    ∃ ε > 0, ∀ c ∈ Set.Ioo 0 ε,
      (∫ θ in Set.Ici (1 / (1 + 0 : ℝ)), p θ) * (1 - κ 0) /
          (1 - ∫ θ in Set.Ici (1 / (1 + 0 : ℝ)), p θ) <
        (∫ θ in Set.Ici (1 / (1 + c)), p θ) * (1 - κ c) /
          (1 - ∫ θ in Set.Ici (1 / (1 + c)), p θ) := by
  set S0 : ℝ := ∫ θ in Set.Ici (1 : ℝ), p θ with hS0
  -- tail integral as a function of the threshold
  have hG : ∀ a : ℝ, ∫ θ in Set.Ici a, p θ = S0 - ∫ x in (1 : ℝ)..a, p x := by
    intro a
    have h := intervalIntegral.integral_Ici_sub_Ici' (μ := volume) (a := a) (b := 1)
      hpi.integrableOn hpi.integrableOn
    rw [intervalIntegral.integral_symm] at h
    linarith
  have hGd : HasDerivAt (fun a : ℝ => S0 - ∫ x in (1 : ℝ)..a, p x) (-p 1) 1 := by
    have := (hpc.integral_hasStrictDerivAt 1 1).hasDerivAt
    simpa using this.const_sub S0
  have ha : HasDerivAt (fun c : ℝ => 1 / (1 + c)) (-1) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_add 1).inv (by norm_num)
    have e : (fun c : ℝ => 1 / (1 + c)) = (fun x => 1 + id x)⁻¹ := by
      funext c; simp [one_div]
    rw [e]
    have e2 : (-1 : ℝ) = -1 / (1 + id 0) ^ 2 := by norm_num
    rw [e2]; exact h
  have ha0 : (1 : ℝ) / (1 + 0) = 1 := by norm_num
  have hS : HasDerivAt (fun c : ℝ => ∫ θ in Set.Ici (1 / (1 + c)), p θ) (p 1) 0 := by
    have hGd' : HasDerivAt (fun a : ℝ => S0 - ∫ x in (1 : ℝ)..a, p x) (-p 1) (1 / (1 + 0)) := by
      rw [ha0]; exact hGd
    have := hGd'.comp (0 : ℝ) ha
    have e : (fun c : ℝ => ∫ θ in Set.Ici (1 / (1 + c)), p θ) =
        (fun a : ℝ => S0 - ∫ x in (1 : ℝ)..a, p x) ∘ (fun c : ℝ => 1 / (1 + c)) := by
      funext c; simp only [Function.comp_apply]; exact hG _
    rw [e]; exact this.congr_deriv (by ring)
  have hSv : (∫ θ in Set.Ici (1 / (1 + (0 : ℝ))), p θ) = S0 := by rw [ha0]
  have hD : (1 : ℝ) - S0 ≠ 0 := by linarith
  have hW : HasDerivAt (fun c : ℝ => (∫ θ in Set.Ici (1 / (1 + c)), p θ) * (1 - κ c) /
        (1 - ∫ θ in Set.Ici (1 / (1 + c)), p θ))
      (p 1 / (1 - S0) ^ 2) 0 := by
    have hN := hS.mul ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hκ)
    have hDd := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hS
    have := hN.div hDd (by simp only [Pi.sub_apply]; rw [hSv]; exact hD)
    refine this.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply]
    rw [hSv, hκ0]
    field_simp
    ring
  refine ⟨hW, ?_⟩
  have hpos : 0 < p 1 / (1 - S0) ^ 2 := div_pos hp1 (by positivity)
  have hsl := hasDerivAt_iff_tendsto_slope.mp hW
  have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < slope (fun c : ℝ => (∫ θ in Set.Ici (1 / (1 + c)), p θ) *
      (1 - κ c) / (1 - ∫ θ in Set.Ici (1 / (1 + c)), p θ)) 0 c :=
    (hsl.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_gt hx))).eventually
      (lt_mem_nhds hpos)
  have hev2 := hev.and self_mem_nhdsWithin
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev2
  refine ⟨u, hu, fun c hc => ?_⟩
  obtain ⟨h1, h2⟩ := hsub hc
  rw [slope_def_field] at h1
  have h2' : (0 : ℝ) < c := h2
  have := (div_pos_iff_of_pos_right (by linarith : (0 : ℝ) < c - 0)).1 h1
  linarith

end ReputationExit.FN22Aux


open MeasureTheory in
theorem solution (p κ : ℝ → ℝ) (hpc : Continuous p) (hpi : Integrable p) (hp1 : 0 < p 1)
    (hS1 : ∫ θ in Set.Ici (1 : ℝ), p θ < 1) (hκ0 : κ 0 = 0) (hκ : HasDerivAt κ 0 0) :
    HasDerivAt (fun c : ℝ => (∫ θ in Set.Ici (1 / (1 + c)), p θ) * (1 - κ c) /
        (1 - ∫ θ in Set.Ici (1 / (1 + c)), p θ))
      (p 1 / (1 - ∫ θ in Set.Ici (1 : ℝ), p θ) ^ 2) 0 ∧
    ∃ ε > 0, ∀ c ∈ Set.Ioo 0 ε,
      (∫ θ in Set.Ici (1 / (1 + 0 : ℝ)), p θ) * (1 - κ 0) /
          (1 - ∫ θ in Set.Ici (1 / (1 + 0 : ℝ)), p θ) <
        (∫ θ in Set.Ici (1 / (1 + c)), p θ) * (1 - κ c) /
          (1 - ∫ θ in Set.Ici (1 / (1 + c)), p θ) :=
  ReputationExit.FN22Aux.main p κ hpc hpi hp1 hS1 hκ0 hκ
