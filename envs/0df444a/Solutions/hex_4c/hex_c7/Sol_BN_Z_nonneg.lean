-- Prove2me | solution 1 for BN.Z_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:38:50.067924+00:00
-- url     : https://prove2.me/submissions/78e5dea8-a38e-403c-9bb9-5eb48c39cfb4

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_e6.hex_28.Def_BN_Kernel_Signs
import Theorems.hex_cd.hex_de.Thm_BN_h_nonneg
import Theorems.hex_3a.hex_4b.Thm_BN_a0_pos


set_option autoImplicit true
open BN
open Finset
open scoped BigOperators
noncomputable section
variable {k : ℕ} (t q : Fin k → ℝ)
namespace BN
theorem _root_.solution (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ) {x : ℝ} (_hx : 0 ≤ x) :
    0 ≤ Z t q γ x := by
  unfold Z
  exact add_nonneg (mul_nonneg hγ.le (sq_nonneg x))
    (mul_nonneg (add_nonneg hγ.le (a0_pos t q hq).le) (h_nonneg t q hq x))
end BN
