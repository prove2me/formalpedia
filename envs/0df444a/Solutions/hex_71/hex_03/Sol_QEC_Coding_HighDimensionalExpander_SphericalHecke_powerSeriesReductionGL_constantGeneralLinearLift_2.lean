-- Prove2me | solution 2 for QEC.Coding.HighDimensionalExpander.SphericalHecke.powerSeriesReductionGL_constantGeneralLinearLift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:13:32.388509+00:00
-- url     : https://prove2.me/submissions/f52120e1-4908-4404-a5dd-efb046794525

import Definitions.hex_c4.hex_2f.Def_QEC_Coding_HighDimensionalExpander_Hecke_CartanDecomposition
import Definitions.hex_84.hex_43.Def_QEC_Coding_HighDimensionalExpander_Combinatorics_FiniteGrassmannian
import Definitions.hex_f6.hex_0d.Def_QEC_Coding_HighDimensionalExpander_Combinatorics_LocalLinkReduction
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.SphericalHecke
open scoped MatrixGroups
open QEC.Coding.HighDimensionalExpander.FiniteGeometry
theorem solution
    (k : Type*) [Field k] (d : ℕ)
    (g : GL (Fin d) k) :
    powerSeriesReductionGL k d (constantGeneralLinearLift k d g) = g := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
