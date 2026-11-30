-- Prove2me | solution 1 for BN.rotateTo_normalize_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:29:35.731237+00:00
-- url     : https://prove2.me/submissions/d092be4d-8966-4c56-8ffe-096b10fce7e8

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
import Theorems.hex_16.hex_90.Thm_BN_normalize_inner
import Theorems.hex_dd.hex_76.Thm_BN_smul_normalize
import Theorems.hex_ed.hex_ef.Thm_BN_rotateTo_smul
import Theorems.hex_bd.hex_41.Thm_BN_rotateTo_eq_z0

set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    rotateTo (normalize v) v = euclid v • z0 := by
  calc
    rotateTo (normalize v) v
        = rotateTo (normalize v) (euclid v • normalize v) := by
          rw [smul_normalize hv]
    _ = euclid v • rotateTo (normalize v) (normalize v) :=
          rotateTo_smul _ _ _
    _ = euclid v • z0 := by
          rw [rotateTo_eq_z0 _ (normalize_inner hv)]
end BN
