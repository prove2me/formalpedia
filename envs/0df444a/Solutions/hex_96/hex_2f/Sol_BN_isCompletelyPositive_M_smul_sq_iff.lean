-- Prove2me | solution 1 for BN.isCompletelyPositive_M_smul_sq_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:09:00.285601+00:00
-- url     : https://prove2.me/submissions/371d7d30-a365-4ab8-bcaa-35223b56e9f8

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
import Theorems.hex_2a.hex_10.Thm_BN_IsCompletelyPositive_smul
import Theorems.hex_95.hex_cb.Thm_BN_M_smul_sq


set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution {c : ℝ} (hc : 0 < c) (X : Matrix n n ℝ) :
    IsCompletelyPositive (M X) ↔ IsCompletelyPositive (M ((c ^ 2) • X)) := by
  rw [M_smul_sq hc.le]
  constructor
  · exact fun h => h.smul (pow_nonneg hc.le 4)
  · intro h
    have hc4 : (c ^ 4) ≠ 0 := pow_ne_zero 4 hc.ne'
    have : M X = (c ^ 4)⁻¹ • ((c ^ 4) • M X) :=
      (inv_smul_smul₀ hc4 (M X)).symm
    rw [this]
    exact h.smul (inv_nonneg.mpr (pow_nonneg hc.le 4))
end BN
