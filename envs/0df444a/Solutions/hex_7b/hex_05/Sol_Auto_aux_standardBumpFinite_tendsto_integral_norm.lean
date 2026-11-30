-- Prove2me | solution 1 for Auto.aux_standardBumpFinite_tendsto_integral_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:58:41.219377+00:00
-- url     : https://prove2.me/submissions/7ee45f6b-900c-49df-b319-48c81019018c

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_4b.hex_38.Thm_Auto_aux_continuous_standardBumpFinite
public import Theorems.hex_5f.hex_19.Thm_Auto_aux_standardBump_aestronglyMeasurable
public import Theorems.hex_d3.hex_f6.Thm_Auto_standardBumpProperties_l1Convergence

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    Tendsto (fun n : ℕ => ∫ x : ℝ, |standardBumpFinite n x - standardBump x|)
      atTop (nhds 0) := by
  have hmeas : ∀ n : ℕ,
      AEStronglyMeasurable (standardBumpFinite n - standardBump) volume := fun n =>
    (aux_continuous_standardBumpFinite n).aestronglyMeasurable.sub
      aux_standardBump_aestronglyMeasurable
  have heq (n : ℕ) :
      (∫ x : ℝ, |standardBumpFinite n x - standardBump x|) =
        (eLpNorm (standardBumpFinite n - standardBump) 1 volume).toReal := by
    rw [show (fun x : ℝ => |standardBumpFinite n x - standardBump x|) =
      fun x : ℝ => ‖(standardBumpFinite n - standardBump) x‖ by
      funext x
      simp only [Pi.sub_apply, Real.norm_eq_abs]]
    rw [integral_norm_eq_lintegral_enorm (hmeas n), ← eLpNorm_one_eq_lintegral_enorm]
  have hlim := (ENNReal.tendsto_toReal (by simp : (0 : ENNReal) ≠ ⊤)).comp
    standardBumpProperties_l1Convergence
  apply hlim.congr'
  filter_upwards [] with n
  exact (heq n).symm
end Auto
