-- Prove2me | solution 3 for QEC.Coding.HighDimensionalExpander.SphericalHecke.powerSeriesReductionGL_constantGeneralLinearLift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:34:19.449614+00:00
-- url     : https://prove2.me/submissions/42f05233-a660-461b-8ccc-340ff1ca72db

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold powerSeriesReductionGL; try unfold constantGeneralLinearLift; first | rfl | omega | ring | norm_num | simp_all | grind)
