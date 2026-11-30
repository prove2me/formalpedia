-- Prove2me | solution 1 for BN.inner_rankTwo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:00:28.225057+00:00
-- url     : https://prove2.me/submissions/d208e215-d748-429f-b2d4-0f15eda0527f

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_d0.hex_b3.Def_BN_Spectral_Variational
import Theorems.hex_59.hex_8f.Thm_BN_Spectral_Variational_inner_smul_vecMulVec
import Theorems.hex_d1.hex_19.Thm_BN_inner_add_right
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Finset
open scoped InnerProductSpace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution (C : Matrix n n ℝ) (u v : n → ℝ) (α β : ℝ) :
    inner C (α • vecMulVec u u + β • vecMulVec v v) =
      α * (u ⬝ᵥ C *ᵥ u) + β * (v ⬝ᵥ C *ᵥ v) := by
  simp [inner_add_right, inner_smul_vecMulVec]
end BN
