-- Prove2me | solution 1 for DeliveryDisclosure.InfoEffort.h_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:45:34.972006+00:00
-- url     : https://prove2.me/submissions/1366d1af-8f2c-4dfb-8fdf-f64932031168

import Mathlib
import Definitions.hex_b0.hex_76.Def_DeliveryDisclosure_InfoEffort_Model

set_option autoImplicit false
open Filter Topology
open DeliveryDisclosure.InfoEffort

private theorem optV_upper (P : Params) (hP : Standing P) (ϕ : ℝ) :
    optV P ϕ ≤ Vbar P := by
  classical
  rcases hP with ⟨hΛ, hβr, hβt, hρ, hω, hc, hb, hcapacity⟩
  have hplan : P.c ≤ (optPlan P ϕ).1 ∧ 0 ≤ (optPlan P ϕ).2 := by
    unfold optPlan
    split_ifs with hex
    · exact ⟨(Classical.choose_spec hex).1.1, (Classical.choose_spec hex).1.2.1⟩
    · simp
  have hcoeff : 0 ≤ P.βr * P.ρ := (mul_pos hβr hρ).le
  have hcost : 0 ≤ P.βt * (optPlan P ϕ).2 := mul_nonneg hβt.le hplan.2
  have hterm :
      P.βr * P.ρ * (1 - Real.exp (-(P.μ - optDem P ϕ) * (optPlan P ϕ).2))
        ≤ P.βr * P.ρ := by
    have hh := mul_nonneg hcoeff
      (Real.exp_pos (-(P.μ - optDem P ϕ) * (optPlan P ϕ).2)).le
    nlinarith
  dsimp only [optV, Vdet, Vbar]
  linarith [hplan.1]

theorem solution (P : Params) (hP : Standing P) :
    Filter.Tendsto (h P) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hStanding := hP
  rcases hP with ⟨hΛ, hβr, hβt, hρ, hω, hc, hb, hcapacity⟩
  let l : Filter ℝ := nhdsWithin 0 (Set.Ioi 0)
  have hω0 : 0 < ωθ P 0 := by
    unfold ωθ
    apply Real.sqrt_pos.2
    nlinarith [sq_nonneg P.βr, sq_pos_of_pos hω]
  have hωcont : Continuous (ωθ P) := by
    unfold ωθ
    fun_prop
  have hωlim : Tendsto (ωθ P) l (𝓝 (ωθ P 0)) :=
    (hωcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcoef : Tendsto (fun ϕ : ℝ => P.b * ωθ P ϕ / P.βr ^ 2) l
      (𝓝 (P.b * ωθ P 0 / P.βr ^ 2)) :=
    (tendsto_const_nhds.mul hωlim).div_const _
  have hcoefpos : 0 < P.b * ωθ P 0 / P.βr ^ 2 :=
    div_pos (mul_pos hb hω0) (sq_pos_of_pos hβr)
  have hinv : Tendsto (fun ϕ : ℝ => ϕ⁻¹) l atTop := tendsto_inv_nhdsGT_zero
  have hfirst : Tendsto (fun ϕ : ℝ => (P.b * ωθ P ϕ / P.βr ^ 2) * ϕ⁻¹) l atTop :=
    Filter.Tendsto.pos_mul_atTop hcoefpos hcoef hinv
  have hcorr : Tendsto (fun ϕ : ℝ => (Vbar P - P.Ve) / ωθ P ϕ) l
      (𝓝 ((Vbar P - P.Ve) / ωθ P 0)) :=
    tendsto_const_nhds.div hωlim (ne_of_gt hω0)
  have hbase : Tendsto (fun ϕ : ℝ => (P.b * ωθ P ϕ / P.βr ^ 2) * ϕ⁻¹ -
      (Vbar P - P.Ve) / ωθ P ϕ) l atTop := by
    simpa only [sub_eq_add_neg] using hfirst.atTop_add hcorr.neg
  refine tendsto_atTop_mono' l ?_ hbase
  filter_upwards [hωlim.eventually (Ioi_mem_nhds hω0)] with ϕ hωϕ
  have hdiv : (optV P ϕ - P.Ve) / ωθ P ϕ ≤ (Vbar P - P.Ve) / ωθ P ϕ :=
    div_le_div_of_nonneg_right (sub_le_sub_right (optV_upper P hStanding ϕ) P.Ve)
      (le_of_lt hωϕ)
  have halg : (P.b * ωθ P ϕ / P.βr ^ 2) * ϕ⁻¹ =
      P.b * ωθ P ϕ / (P.βr ^ 2 * ϕ) := by
    rw [← div_eq_mul_inv, div_div]
  change (P.b * ωθ P ϕ / P.βr ^ 2) * ϕ⁻¹ - (Vbar P - P.Ve) / ωθ P ϕ ≤
    P.b * ωθ P ϕ / (P.βr ^ 2 * ϕ) - (optV P ϕ - P.Ve) / ωθ P ϕ
  rw [halg]
  exact sub_le_sub_left hdiv _
