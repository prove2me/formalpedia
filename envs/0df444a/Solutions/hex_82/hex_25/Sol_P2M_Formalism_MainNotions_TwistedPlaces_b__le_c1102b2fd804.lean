-- Prove2me | solution 1 for P2M_Formalism_MainNotions_TwistedPlaces_b__le_c1102b2fd804
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:52:52.265948+00:00
-- url     : https://prove2.me/submissions/845dd837-b992-4895-a1a5-1c0c081d493d

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_8b.hex_a7.Thm_Formalism_MainNotions_TwistedPlaces_b_eq
import Theorems.hex_57.hex_db.Thm_P2M_Formalism_MainNotions_TwistedPlaces_b__eq_f706fd036177

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution : L.sc.b' ≤ L.sc.b / 8 := by
  have hx := L.sc.one_lt_alt
  have hb : 0 < L.sc.b := by
    rw [b_eq]
    exact Real.exp_pos _
  have hXp : 0 < L.sc.X' := by
    show 0 < Real.exp _
    exact Real.exp_pos _
  have hX : 8 * L.sc.x ≤ L.sc.X' := hL.X8
  rw [b'_eq, div_le_iff₀ hXp]
  nlinarith [mul_le_mul_of_nonneg_left hX (by linarith : (0 : ℝ) ≤ L.sc.b / 8)]
end Formalism.MainNotions.TwistedPlaces
