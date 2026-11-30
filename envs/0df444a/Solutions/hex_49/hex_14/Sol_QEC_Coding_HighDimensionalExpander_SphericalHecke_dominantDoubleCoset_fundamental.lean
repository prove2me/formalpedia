-- Prove2me | solution 1 for QEC.Coding.HighDimensionalExpander.SphericalHecke.dominantDoubleCoset_fundamental
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T12:07:20.372352+00:00
-- url     : https://prove2.me/submissions/dd046000-f6d8-4cf0-abc5-e3992a5b5a9f

import Definitions.hex_5e.hex_5f.Def_QEC_Coding_HighDimensionalExpander_Hecke_SphericalHecke
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.Rev
import Definitions.hex_c4.hex_2f.Def_QEC_Coding_HighDimensionalExpander_Hecke_CartanDecomposition
import Theorems.hex_80.hex_3b.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_dominantCoweight_fundamental
import Theorems.hex_77.hex_b5.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_coe_uniformizerUnit
import Theorems.hex_fc.hex_21.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_diagonalGeneralLinear_apply
attribute [local simp] QEC.Coding.HighDimensionalExpander.SphericalHecke.coe_uniformizerUnit
attribute [local simp] QEC.Coding.HighDimensionalExpander.SphericalHecke.diagonalGeneralLinear_apply



set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.SphericalHecke
open scoped LocalTopology MatrixGroups Pointwise Valued
open Module
universe u
namespace QEC.Coding.HighDimensionalExpander.SphericalHecke
theorem _root_.solution
    (k : Type u) [Field k] (d r : ℕ) :
    dominantDoubleCoset k (fundamentalDominantCoweight d r) =
      fundamentalDoubleCoset k d r := by
  simp [dominantDoubleCoset, fundamentalDoubleCoset,
    dominantCoweight_fundamental]
end QEC.Coding.HighDimensionalExpander.SphericalHecke
