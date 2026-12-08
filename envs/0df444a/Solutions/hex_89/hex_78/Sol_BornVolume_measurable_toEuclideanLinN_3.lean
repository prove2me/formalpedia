-- Prove2me | solution 3 for BornVolume.measurable_toEuclideanLinN
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:33:14.378798+00:00
-- url     : https://prove2.me/submissions/f4414485-fa9b-4d4b-a32d-936db9c36a6c

module
public import Definitions.hex_1c.hex_69.Def_BornVolumeLean_Volume_GaussianFS
public import Definitions.hex_de.hex_54.Def_BornVolumeLean_LinearAlgebra_Projectivization_UnitaryTransitive
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Definitions.hex_49.hex_ff.Def_BornVolumeLean_Volume_GaussianCPN
set_option autoImplicit false
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Matrix Matrix.UnitaryGroup
open scoped LinearAlgebra.Projectivization
open BornVolume
variable {N : ℕ}
theorem solution (U : Matrix.unitaryGroup (Fin N) ℂ) :
    Measurable (Matrix.toEuclideanLin U.val) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold Matrix.toEuclideanLin; try unfold U.val; first | fun_prop | continuity | measurability | simp_all | aesop)
