-- Prove2me | solution 1 for KallMayerSLP.SimpleRecourse.eq_2_57_2_58
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:15:39.850594+00:00
-- url     : https://prove2.me/submissions/d0e8a94a-7da5-499a-857e-714562fdbe62

import Mathlib
import Definitions.hex_ea.hex_57.Def_KallMayerSLP_SimpleRecourse_IsMSRTData
import Definitions.hex_de.hex_27.Def_KallMayerSLP_SimpleRecourse_msrt
import Definitions.hex_62.hex_41.Def_KallMayerSLP_SimpleRecourse_expectedMSRT
import Definitions.hex_91.hex_01.Def_KallMayerSLP_SimpleRecourse_mixtureH
import Definitions.hex_0f.hex_61.Def_KallMayerSLP_SimpleRecourse_mixtureCdf
import Theorems.hex_e7.hex_da.Thm_KallMayerSLP_SimpleRecourse_theorem_2_8

open MeasureTheory ProbabilityTheory Filter Topology
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology KallMayerSLP.SimpleRecourse

theorem solution {K : ℕ} (α β u l : Fin K → ℝ) (hd : IsMSRTData K α β u l) (γ : ℝ)
    (P : Measure ℝ) [IsProbabilityMeasure P] (hP : Integrable (fun ξ => ξ) P) :
    (∀ z : ℝ, expectedMSRT α β u l γ P z = ∫ ξ, msrt α β u l γ z ξ ∂P) ∧
    (∀ k : Fin K, ⇑(cdf (P.map (fun ξ => ξ - u k))) = fun ξ => cdf P (ξ + u k)) ∧
    (∀ k : Fin K, ⇑(cdf (P.map (fun ξ => ξ + l k))) = fun ξ => cdf P (ξ - l k)) ∧
    (∀ z : ℝ, expectedMSRT α β u l γ P z + γ =
      ∑ k, α k * ∫ ξ, (ξ - z)⁺ ∂(P.map (fun ξ => ξ - u k)) +
        ∑ k, β k * ∫ ξ, (ξ - z)⁻ ∂(P.map (fun ξ => ξ + l k))) ∧
    Monotone (mixtureH α β u l P) ∧
    (∀ x : ℝ, ContinuousWithinAt (mixtureH α β u l P) (Set.Ici x) x) ∧
    (∀ ξ : ℝ, 0 ≤ mixtureH α β u l P ξ) ∧
    Tendsto (mixtureH α β u l P) atBot (𝓝 0) ∧
    Tendsto (mixtureH α β u l P) atTop (𝓝 (∑ k, (α k + β k))) ∧
    0 < ∑ k, (α k + β k) ∧
    Monotone (mixtureCdf α β u l P) ∧
    (∀ x : ℝ, ContinuousWithinAt (mixtureCdf α β u l P) (Set.Ici x) x) ∧
    Tendsto (mixtureCdf α β u l P) atBot (𝓝 0) ∧
    Tendsto (mixtureCdf α β u l P) atTop (𝓝 1) := by
  have h28 := theorem_2_8 α β u l hd γ P hP
  obtain ⟨ν, hν, hcdf⟩ := h28.1
  letI : IsProbabilityMeasure ν := hν
  have hH : mixtureH α β u l P = fun ξ => (∑ k, (α k+β k)) * cdf ν ξ := by
    funext ξ
    have hx := congrFun hcdf ξ
    unfold mixtureCdf at hx
    calc
      mixtureH α β u l P ξ = (mixtureH α β u l P ξ / ∑ k, (α k+β k)) *
          (∑ k, (α k+β k)) := (div_mul_cancel₀ _ (ne_of_gt hd.sum_pos)).symm
      _ = _ := by rw [← hx]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hd.sum_pos, ?_, ?_, ?_, ?_⟩
  · intro z
    have hu (k : Fin K) : Integrable (fun ξ : ℝ => ξ-z-u k) P :=
      (hP.sub (integrable_const z)).sub (integrable_const (u k))
    have hl (k : Fin K) : Integrable (fun ξ : ℝ => ξ-z+l k) P :=
      (hP.sub (integrable_const z)).add (integrable_const (l k))
    have hnum : Integrable (fun ξ => ∑ k, (α k*(ξ-z-u k)⁺+β k*(ξ-z+l k)⁻)) P :=
      integrable_finsetSum Finset.univ (fun k _ =>
        ((hu k).pos_part.const_mul (α k)).add ((hl k).neg_part.const_mul (β k)))
    unfold expectedMSRT msrt
    rw [integral_sub hnum (integrable_const γ)]
    simp
  · intro k
    funext ξ
    letI : IsProbabilityMeasure (P.map (fun ξ => ξ-u k)) :=
      Measure.isProbabilityMeasure_map (by fun_prop)
    rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
      Measure.map_apply (by fun_prop) measurableSet_Iic]
    congr 2
    ext t
    simp [sub_le_iff_le_add]
  · intro k
    funext ξ
    letI : IsProbabilityMeasure (P.map (fun ξ => ξ+l k)) :=
      Measure.isProbabilityMeasure_map (by fun_prop)
    rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
      Measure.map_apply (by fun_prop) measurableSet_Iic]
    congr 2
    ext t
    simp [le_sub_iff_add_le]
  · intro z
    have he := h28.2 ν hν hcdf
    linarith [he.1 z, he.2.1 z]
  · rw [hH]
    intro x y hxy
    exact mul_le_mul_of_nonneg_left ((monotone_cdf ν) hxy) hd.sum_pos.le
  · rw [hH]
    intro x
    exact continuousWithinAt_const.mul ((cdf ν).right_continuous x)
  · rw [hH]
    intro ξ
    exact mul_nonneg hd.sum_pos.le (cdf_nonneg ν ξ)
  · rw [hH]
    simpa only [mul_zero] using (tendsto_cdf_atBot ν).const_mul (∑ k, (α k+β k))
  · rw [hH]
    simpa only [mul_one] using (tendsto_cdf_atTop ν).const_mul (∑ k, (α k+β k))
  · rw [← hcdf]
    exact monotone_cdf ν
  · rw [← hcdf]
    exact (cdf ν).right_continuous
  · rw [← hcdf]
    exact tendsto_cdf_atBot ν
  · rw [← hcdf]
    exact tendsto_cdf_atTop ν

