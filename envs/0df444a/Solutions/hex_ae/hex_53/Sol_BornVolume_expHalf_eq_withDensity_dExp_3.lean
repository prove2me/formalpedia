-- Prove2me | solution 3 for BornVolume.expHalf_eq_withDensity_dExp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:34:08.539467+00:00
-- url     : https://prove2.me/submissions/4f55976a-b1bf-4a95-b6cc-afff825577dc

module
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.LinearAlgebra.Matrix.Block
public import Definitions.hex_b5.hex_c5.Def_BornVolumeLean_Volume_MomentMarginalUniform
public import Definitions.hex_d9.hex_ba.Def_BornVolumeLean_MeasureTheory_LintegralFintypeProd
public import Definitions.hex_fc.hex_97.Def_BornVolumeLean_Volume_MomentRatioUniformN
set_option autoImplicit false
@[expose] public section
public section
open MeasureTheory Real Set
open scoped ENNReal
open BornVolume
variable {M : ℕ}
theorem solution : expHalf = volume.withDensity dExp := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold expHalf; try unfold volume.withDensity; try unfold dExp; first | rfl | ring | abel | norm_num | simp_all | grind)
