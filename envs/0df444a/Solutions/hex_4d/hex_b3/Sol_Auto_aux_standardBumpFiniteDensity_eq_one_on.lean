-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_eq_one_on
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:32:01.361642+00:00
-- url     : https://prove2.me/submissions/6b023aa5-4020-4d27-9e77-fefbfdbd5a77

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_6f.hex_9c.Thm_Auto_aux_standardBumpRadius_pos
public import Theorems.hex_a5.hex_39.Thm_Auto_aux_standardBumpRadiusSum_succ
public import Theorems.hex_cd.hex_a7.Thm_Auto_aux_standardBumpIntervalDensity_support
public import Theorems.hex_a1.hex_6a.Thm_Auto_aux_standardBumpIntervalDensity_integral_one
public import Theorems.hex_0f.hex_d4.Thm_Auto_aux_standardBumpConvolution_eq_one_on

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) (x : ℝ)
    (hx : x ∈ Set.Icc (-(3 / 4 : ℝ) + aux_standardBumpRadiusSum n)
      (3 / 4 - aux_standardBumpRadiusSum n)) :
    aux_standardBumpFiniteDensity n x = 1 := by
  induction n generalizing x with
  | zero =>
      change aux_standardBumpBaseDensity x = 1
      have hx' : x ∈ Set.Icc (-(3 / 4 : ℝ)) (3 / 4) := by
        simpa [aux_standardBumpRadiusSum] using hx
      rw [aux_standardBumpBaseDensity, Set.indicator_of_mem hx']
  | succ n ih =>
      rw [aux_standardBumpFiniteDensity]
      apply aux_standardBumpConvolution_eq_one_on _ _
        (-(3 / 4 : ℝ) + aux_standardBumpRadiusSum n)
        (3 / 4 - aux_standardBumpRadiusSum n) (aux_standardBumpRadius n) x
        (aux_standardBumpIntervalDensity_support _)
        (aux_standardBumpIntervalDensity_integral_one _ (aux_standardBumpRadius_pos _))
        (fun z hz => ih z hz)
      rcases hx with ⟨hxlo, hxhi⟩
      constructor
      · calc
          -(3 / 4 : ℝ) + aux_standardBumpRadiusSum n + aux_standardBumpRadius n =
              -(3 / 4 : ℝ) + aux_standardBumpRadiusSum (n + 1) := by
                rw [aux_standardBumpRadiusSum_succ]
                ring
          _ ≤ x := hxlo
      · calc
          x ≤ 3 / 4 - aux_standardBumpRadiusSum (n + 1) := hxhi
          _ = (3 / 4 - aux_standardBumpRadiusSum n) - aux_standardBumpRadius n := by
            rw [aux_standardBumpRadiusSum_succ]
            ring
end Auto
