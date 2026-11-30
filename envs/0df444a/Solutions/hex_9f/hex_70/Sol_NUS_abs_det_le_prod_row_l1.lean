-- Prove2me | solution 1 for NUS.abs_det_le_prod_row_l1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:41:50.479853+00:00
-- url     : https://prove2.me/submissions/d1de6637-5fc7-41c0-aa7b-77152a7e81eb

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
import Theorems.hex_a1.hex_94.Thm_NUS_abs_det_le_prod_col_l1
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open Finset Matrix
namespace NUS
theorem _root_.solution {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) :
    |A.det| ≤ ∏ r, ∑ c, |A r c| := by
  have h := abs_det_le_prod_col_l1 Aᵀ
  rw [Matrix.det_transpose] at h
  simpa using h
end NUS
