-- Prove2me | solution 1 for LiCriterion.liTerm_add_liTerm_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:52:56.151783+00:00
-- url     : https://prove2.me/submissions/9b52cc17-73b9-4d07-aa80-5d40ca284aff

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import Definitions.hex_0d.hex_85.Def_Lc_LiCriterion_GenusOne

set_option autoImplicit false
open scoped BigOperators
open LiCriterion
noncomputable section
namespace LiCriterion
theorem _root_.solution (m : ℕ) (w : ℂ) :
    liTerm m w + liTerm m w⁻¹ = core m w := by
  simp [liTerm, core, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  norm_num
end LiCriterion
