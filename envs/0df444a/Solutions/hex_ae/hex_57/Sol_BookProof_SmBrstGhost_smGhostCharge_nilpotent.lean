-- Prove2me | solution 1 for BookProof.SmBrstGhost.smGhostCharge_nilpotent
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T09:55:47.814198+00:00
-- url     : https://prove2.me/submissions/6fcd0a90-1481-4ad4-8e5c-515922f5981e

-- Generated from ChapterSmBrstGhost.lean — solution of BookProof.SmBrstGhost.smGhostCharge_nilpotent
import Mathlib
import Definitions.hex_a0.hex_bb.Def_ChapterSmBrstGhost
import Theorems.hex_e8.hex_33.Thm_BookProof_SmBrstGhost_smStruct_antisymm
import Theorems.hex_6c.hex_9f.Thm_BookProof_SmBrstGhost_smStruct_jacobi
import Theorems.hex_3f.hex_aa.Thm_BookProof_SmBrstGhost_smGhostCAR
import Theorems.hex_3c.hex_fd.Thm_BookProof_BRSTNilpotent_brst_charge_nilpotent
import Definitions.hex_b9.hex_e9.Def_ChapterBRSTNilpotent
import Definitions.hex_9e.hex_15.Def_ChapterYangMillsSU3
import Definitions.hex_2e.hex_c5.Def_ChapterSmCarAlgebra
open BookProof.SmBrstGhost




open BookProof.SmCar BookProof.BRSTNilpotent BookProof.YangMillsSU3

noncomputable section

variable {m : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (m : ℕ) {f3 : Fin 8 → Fin 8 → Fin 8 → ℝ}
    (h3anti : ∀ a b c, f3 a b c = -f3 b a c)
    (h3jac : ∀ a b c h : Fin 8, ∑ e, (f3 a b e * f3 e c h + f3 b c e * f3 e a h
      + f3 c a e * f3 e b h) = 0) :
    smGhostCharge m f3 * smGhostCharge m f3 = 0 :=
  brst_charge_nilpotent (smStruct f3) (ghostCre m) (ghostAnn m) (smGhostCAR m)
      (smStruct_antisymm h3anti) (smStruct_jacobi h3jac)
