-- Prove2me | solution 1 for BN.M_eq_zero_of_not_mem_range_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:49:31.865161+00:00
-- url     : https://prove2.me/submissions/c712e9f3-4e01-42b9-a465-4bef4d2d1435

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
import Theorems.hex_a7.hex_ca.Thm_BN_M_eq_zero_of_col_row_zero
import Theorems.hex_ab.hex_8c.Thm_BN_IsTotallyNonneg_apply


set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution {ι : Type*} [Fintype ι]
    {X : Matrix n n ℝ} (hX : X.IsSymm) {e : ι → n}
    (hzero : ∀ i, i ∉ Set.range e → ∀ j, X i j = 0)
    {j : n} (hj : j ∉ Set.range e) (i : n) :
    M X i j = 0 := by
  have hrow : ∀ k, X j k = 0 := hzero j hj
  have hcol : ∀ k, X k j = 0 := fun k => (hX.apply j k).symm ▸ hzero j hj k
  exact M_eq_zero_of_col_row_zero hrow hcol i
end BN
