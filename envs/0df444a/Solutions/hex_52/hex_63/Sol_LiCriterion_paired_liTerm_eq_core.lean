-- Prove2me | solution 1 for LiCriterion.paired_liTerm_eq_core
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T18:28:02.905418+00:00
-- url     : https://prove2.me/submissions/65b95f95-5bd4-4505-809f-c43f44a96a0f

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import Definitions.hex_0d.hex_85.Def_Lc_LiCriterion_GenusOne
import Theorems.hex_8f.hex_d1.Thm_LiCriterion_liTerm_add_liTerm_inv
import Theorems.hex_39.hex_67.Thm_LiCriterion_one_sub_one_div_one_sub_eq_inv_one_sub_one_div

set_option autoImplicit false
open scoped BigOperators
open LiCriterion
noncomputable section
namespace LiCriterion
theorem _root_.solution (m : ℕ) {z : ℂ} (hz : z ≠ 0) (hz1 : z ≠ 1) :
    liTerm m ((1 : ℂ) - (1 : ℂ) / z) + liTerm m ((1 : ℂ) - (1 : ℂ) / (1 - z)) =
      core m ((1 : ℂ) - (1 : ℂ) / z) := by
  set w : ℂ := (1 : ℂ) - (1 : ℂ) / z
  have hw : (1 : ℂ) - (1 : ℂ) / (1 - z) = w⁻¹ := by
    dsimp [w]
    simpa using (one_sub_one_div_one_sub_eq_inv_one_sub_one_div (z := z) hz hz1)
  calc
    liTerm m w + liTerm m ((1 : ℂ) - (1 : ℂ) / (1 - z))
        = liTerm m w + liTerm m w⁻¹ := by
            rw [hw]
    _ = core m w := liTerm_add_liTerm_inv m w
    _ = core m ((1 : ℂ) - (1 : ℂ) / z) := by rfl
end LiCriterion
