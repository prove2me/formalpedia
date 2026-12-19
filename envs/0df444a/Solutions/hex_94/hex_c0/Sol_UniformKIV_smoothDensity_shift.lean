-- Prove2me | solution 1 for UniformKIV.smoothDensity_shift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:26:28.189074+00:00
-- url     : https://prove2.me/submissions/86b82322-f5ea-4eaa-9c4f-05813632fa79

import Mathlib
import Definitions.hex_b8.hex_c6.Def_UniformKIV_smoothDensity

open MeasureTheory UniformKIV

theorem solution {k : ℕ} (n : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin k)))
    [IsProbabilityMeasure ν] (β : ℝ) (μ z : EuclideanSpace ℝ (Fin k)) :
    smoothDensity n ν β z =
      smoothDensity n (ν.map fun y => y - μ) β (z - Real.sqrt n • μ) := by
  unfold smoothDensity
  have hf : Measurable fun y : EuclideanSpace ℝ (Fin k) => y - μ := by fun_prop
  rw [← Measure.pi_map_pi (fun _ => hf.aemeasurable)]
  have hg : Measurable fun (x : Fin n → EuclideanSpace ℝ (Fin k)) (i : Fin n) => x i - μ :=
    measurable_pi_lambda _ fun i => hf.comp (measurable_pi_apply i)
  rw [integral_map hg.aemeasurable (by fun_prop)]
  congr 1; ext y
  have hs : (Real.sqrt n)⁻¹ * (n : ℝ) = Real.sqrt n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h0 : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
      field_simp
      rw [Real.sq_sqrt (by positivity)]
  have key : z - Real.sqrt n • μ - (Real.sqrt n)⁻¹ • ∑ i, (y i - μ) =
      z - (Real.sqrt n)⁻¹ • ∑ i, y i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, hs]
    abel
  rw [key]
