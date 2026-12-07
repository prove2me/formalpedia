-- Prove2me | solution 2 for BornVolume.expHalf_eq_withDensity_dExp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:54.406546+00:00
-- url     : https://prove2.me/submissions/48aee9ac-4085-40b2-ba49-01617381d4d7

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
