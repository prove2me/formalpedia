-- Prove2me | solution 2 for BornVolume.measurable_toEuclideanLinN
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:42:45.496142+00:00
-- url     : https://prove2.me/submissions/d996a602-5ced-4cd1-8a62-2ee9120143ff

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
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
