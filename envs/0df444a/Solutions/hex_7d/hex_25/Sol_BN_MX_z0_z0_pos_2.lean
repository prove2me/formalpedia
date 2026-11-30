-- Prove2me | solution 2 for BN.MX_z0_z0_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:17:45.052435+00:00
-- url     : https://prove2.me/submissions/52b7d6ca-2988-42c5-8101-7d06d12f636c

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Theorems.hex_f1.hex_b5.Thm_P2M_BN_config__nonneg_2ee7ca7d86da
import Theorems.hex_89.hex_1b.Thm_BN_MX_z0_z0

set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
namespace BN
theorem _root_.solution (hs : ∀ i, 0 < s i) (hx : ∀ j, 0 ≤ x j) :
    0 < M (Xconfig s t ρ x) idxZ0 idxZ0 := by
  rw [MX_z0_z0 s t ρ x hs hx]
  linarith [configσ_nonneg hs]
end BN
