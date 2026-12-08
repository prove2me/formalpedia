-- Prove2me | solution 3 for BN.permIdx_z0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:47:05.936375+00:00
-- url     : https://prove2.me/submissions/7f31bf6a-057b-41d4-a70f-776a33cf3f25

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 400000
theorem solution {k p : ℕ} (σ : Equiv.Perm (Fin k)) :
    permIdx (p := p) σ idxZ0 = idxZ0 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold idxZ0; first | rfl | omega | ring | norm_num | simp_all | grind)
