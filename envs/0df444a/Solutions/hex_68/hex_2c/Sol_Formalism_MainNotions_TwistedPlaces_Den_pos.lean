-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.Den_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:14:48.000237+00:00
-- url     : https://prove2.me/submissions/c5366bbb-3616-406f-8f9b-9aa66ede5c1b

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_d4.hex_12.Thm_Formalism_MainNotions_TwistedPlaces_k_ge_five
import Theorems.hex_b5.hex_48.Thm_Formalism_MainNotions_TwistedPlaces_n_ge_one
import Theorems.hex_d8.hex_2a.Thm_Formalism_MainNotions_TwistedPlaces_L_ge_one
import Theorems.hex_bc.hex_6e.Thm_Formalism_MainNotions_TwistedPlaces_Den_ge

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
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution : 0 < Den L := by
  have h1 := L_ge_one L
  have hk : (5 : ℝ) ≤ D.R.k := k_ge_five D
  have hn : (1 : ℝ) ≤ D.R.n := n_ge_one D
  have hpos : 0 < (D.R.k : ℝ) * (D.R.n : ℝ) ^ 2 * large₂ L :=
    mul_pos (mul_pos (by linarith) (pow_pos (by linarith) 2)) (by linarith)
  exact lt_of_lt_of_le hpos (Den_ge L)
end Formalism.MainNotions.TwistedPlaces
