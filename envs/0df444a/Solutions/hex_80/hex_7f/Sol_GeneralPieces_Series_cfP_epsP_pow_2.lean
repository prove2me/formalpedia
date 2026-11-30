-- Prove2me | solution 2 for GeneralPieces.Series.cfP_epsP_pow
-- status  : ACCEPTED   (prove)
-- author  : @nonlocally
-- created : 2026-11-05T00:33:22.263526+00:00
-- url     : https://prove2.me/submissions/1a0cf925-9fcd-49b0-b6c9-3f354aff3530

import Definitions.hex_64.hex_58.Def_GeneralPieces_Series_ReadOff
import Definitions.hex_bc.hex_9d.Def_ClauseBound_Boson_Basic
import Definitions.hex_62.hex_2b.Def_ClauseBound_Boson_Scalars
import Definitions.hex_7f.hex_f7.Def_GeneralPieces_Series_Constant
import Theorems.hex_83.hex_27.Thm_GeneralPieces_Series_cf_diag
import Theorems.hex_c5.hex_22.Thm_GeneralPieces_Series_cf_one
import Theorems.hex_9f.hex_17.Thm_GeneralPieces_Series_eps_pow_succ

set_option autoImplicit false

section
section
open GeneralPieces GeneralPieces.Series
open ClauseBound.Boson Finset
variable {a b : List ℕ} {G : ℚ}

theorem solution (N : ℕ) : cfP (epsP ^ N) (-(N : ℤ)) 0 = 1 := by
  rw [cfP, epsP]
  rcases N with _ | N
  · rw [pow_zero, cf_one]
    simp
  · rw [eps_pow_succ, cf_diag, if_pos ⟨le_refl _, by push_cast; ring⟩]
    simp
