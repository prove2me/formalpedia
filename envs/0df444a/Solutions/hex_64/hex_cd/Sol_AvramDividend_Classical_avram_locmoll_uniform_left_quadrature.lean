-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_uniform_left_quadrature
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:38:31.562593+00:00
-- url     : https://prove2.me/submissions/b9502256-17a9-4e5a-9e17-0c6d05cc1cf9

import Mathlib
import Theorems.hex_4a.hex_f2.Thm_AvramDividend_Classical_avram_locmoll_uniform_step_integral_bound
import Theorems.hex_5d.hex_1a.Thm_AvramDividend_Classical_avram_locmoll_uniform_step_left_limit
import Theorems.hex_db.hex_cd.Thm_AvramDividend_Classical_avram_locmoll_band_uniform_grid_properties
import Theorems.hex_41.hex_5d.Thm_AvramDividend_Classical_avram_locmoll_band_clipped_grid_unique
import Theorems.hex_8d.hex_64.Thm_AvramDividend_Classical_avram_bvb23b_finite_step_indicator_integral
import Theorems.hex_38.hex_46.Thm_AvramDividend_Classical_avram_p2_34dbea70_uniform_source_jump_cells_sided_limits
open AvramDividend.Classical
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    (T θ : ℝ≥0) (hθ : θ ≤ T) (Y : ℝ≥0 → ℝ)
    (hY : ∀ t : ℝ≥0, 0 < t → Tendsto Y (𝓝[<] t) (𝓝 (Function.leftLim Y t)))
    (F : ℝ≥0 → ℝ → ℝ) (hF : Continuous (fun p : ℝ≥0 × ℝ => F p.1 p.2))
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ s < θ, |F s (Y s)| ≤ B) :
    let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0)*T/((n : ℝ≥0)+1)
    let c : ℕ → ℕ → ℝ := fun n i => if u n i < θ then F (u n i) (Y (u n i)) else 0
    let Q : ℕ → ℝ := fun n => ∑ i ∈ Finset.range (n+1), ((T : ℝ)/((n : ℝ)+1))*c n i
    (∀ n, |Q n| ≤ (T : ℝ)*B) ∧
      Tendsto Q atTop (𝓝 (∫ t in Ioc (0 : ℝ) (θ : ℝ),
        F t.toNNReal (Function.leftLim Y t.toNNReal))) := by 
  classical
  intro u c Q
  have hc : ∀ n i, |c n i| ≤ B := by
    intro n i
    by_cases h : u n i < θ
    · simpa only [c,if_pos h] using hb _ h
    · simp only [c,if_neg h,abs_zero]; exact hB
  have hQ : ∀ n, |Q n| ≤ (T : ℝ)*B := by
    intro n
    dsimp [Q]
    calc
      _ ≤ ∑ i ∈ Finset.range (n+1), |((T : ℝ)/((n : ℝ)+1))*c n i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (n+1), ((T : ℝ)/((n : ℝ)+1))*B := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul,abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hc n i) (by positivity)
      _ = _ := by simp [Finset.sum_const] <;> field_simp <;> ring
  refine ⟨hQ,?_⟩
  let μ : Measure ℝ := volume.restrict (Ioc 0 (T : ℝ))
  haveI : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Ioc]⟩
  obtain ⟨hm,hd,he⟩ := avram_locmoll_uniform_step_integral_bound T c B hB hc
  have hl := avram_locmoll_uniform_step_left_limit T θ hθ Y hY F hF B hB hb
  have h := tendsto_integral_of_dominated_convergence (fun _ : ℝ => B) hm (integrable_const B) hd hl
  rw [show (∫ t, (if t ≤ (θ : ℝ) then F t.toNNReal (Function.leftLim Y t.toNNReal) else 0) ∂μ) =
    ∫ t in Ioc (0 : ℝ) (θ : ℝ), F t.toNNReal (Function.leftLim Y t.toNNReal) by
      change (∫ t, (Iic (θ : ℝ)).indicator (fun t => F t.toNNReal (Function.leftLim Y t.toNNReal)) t ∂μ) = _
      rw [integral_indicator measurableSet_Iic]
      change (∫ t, _ ∂((volume.restrict (Ioc 0 (T : ℝ))).restrict (Iic (θ : ℝ)))) = _
      rw [Measure.restrict_restrict measurableSet_Iic]
      have hs : Iic (θ : ℝ) ∩ Ioc (0 : ℝ) (T : ℝ) = Ioc 0 (θ : ℝ) := by
        ext t
        constructor
        · intro ht
          exact ⟨ht.2.1, ht.1⟩
        · intro ht
          exact ⟨ht.2, ht.1, ht.2.trans (NNReal.coe_le_coe.mpr hθ)⟩
      rw [hs]] at h
  have heq (n : ℕ) : (∫ t, (∑ i ∈ Finset.range (n+1), if t ∈ Ioc (u n i : ℝ) (u n (i+1) : ℝ) then c n i else 0) ∂μ) = Q n := he n
  have hseq : (fun n => ∫ t, (∑ i ∈ Finset.range (n+1), if t ∈ Ioc (u n i : ℝ) (u n (i+1) : ℝ) then c n i else 0) ∂μ) = Q := funext heq
  change Tendsto (fun n => ∫ t, (∑ i ∈ Finset.range (n+1), if t ∈ Ioc (u n i : ℝ) (u n (i+1) : ℝ) then c n i else 0) ∂μ) atTop _ at h
  rw [hseq] at h
  exact h
