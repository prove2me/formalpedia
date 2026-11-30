-- Prove2me | solution 1 for BN.MX_zBlock_posDef
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:36:03.487662+00:00
-- url     : https://prove2.me/submissions/aec68f42-8d49-4f72-b6e8-2b0e3ca2275b

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Theorems.hex_74.hex_fb.Thm_BN_zGram_posSemidef
import Theorems.hex_5f.hex_83.Thm_BN_MX_zBlock_eq
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix
import Theorems.hex_85.hex_b5.Thm_BN_configD_pos


set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
namespace BN
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j) :
    ((M (Xconfig s t ρ x)).submatrix (idxZ (p := p)) (idxZ (p := p))).PosDef := by
  rw [MX_zBlock_eq s t ρ x hs ht hρ]
  refine PosDef.posSemidef_add (zGram_posSemidef s t) ?_
  exact PosDef.diagonal fun i ↦ mul_pos (hs i) (configD_pos t hρ x i)
end BN
