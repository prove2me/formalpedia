-- Prove2me | solution 1 for Auto.aux_fourier_standardBumpFinite_succ_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:05:03.570546+00:00
-- url     : https://prove2.me/submissions/a3466641-a088-4440-ad55-f5185294294d

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_8b.hex_66.Thm_Auto_aux_integrable_standardBumpFinite_succ
public import Theorems.hex_fd.hex_0f.Thm_Auto_aux_integrable_standardBump
public import Theorems.hex_7b.hex_05.Thm_Auto_aux_standardBumpFinite_tendsto_integral_norm
public import Theorems.hex_11.hex_df.Thm_Auto_aux_norm_fourier_sub_le_integral

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (xi : ℝ) :
    Tendsto (fun n : ℕ => 𝓕 (fun x : ℝ => (standardBumpFinite (n + 1) x : ℂ)) xi)
      atTop (nhds (𝓕 (fun x : ℝ => (standardBump x : ℂ)) xi)) := by
  rw [Metric.tendsto_atTop]
  intro eps heps
  have hshift := (Filter.tendsto_add_atTop_iff_nat 1).2
    aux_standardBumpFinite_tendsto_integral_norm
  rw [Metric.tendsto_atTop] at hshift
  rcases hshift eps heps with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  exact (aux_norm_fourier_sub_le_integral (standardBumpFinite (n + 1)) standardBump
    (aux_integrable_standardBumpFinite_succ n) aux_integrable_standardBump xi).trans_lt
      (by
        simpa only [Real.dist_eq, sub_zero,
          abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] using hN n hn)
end Auto
