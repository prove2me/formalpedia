-- Prove2me | solution 1 for DirichletTransform.carlsonAffineForm_mem_slitPlane
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:00:58.40152+00:00
-- url     : https://prove2.me/submissions/0e0575dc-599a-4c4a-a353-81e272bbcf28

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Definitions.hex_90.hex_43.Def_Carlson_R_Basic
public import Theorems.hex_1b.hex_1e.Thm_DirichletTransform_carlsonAffineForm_mem_rightHalfPlane
public import Theorems.hex_50.hex_69.Thm_DirichletTransform_carlsonRightHalfPlane_subset_slitPlane

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain)
    {u : ι → ℝ} (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    carlsonAffineForm z u ∈ slitPlane :=
  carlsonRightHalfPlane_subset_slitPlane (carlsonAffineForm_mem_rightHalfPlane hz hu)
end DirichletTransform
