-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.b_div_lStar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:36:54.393138+00:00
-- url     : https://prove2.me/submissions/26f94c28-3421-41b2-ac3d-c873fabfd765

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_2a.hex_09.Thm_Formalism_MainNotions_TwistedPlaces_m_ge_one
import Theorems.hex_8b.hex_a7.Thm_Formalism_MainNotions_TwistedPlaces_b_eq
import Theorems.hex_d3.hex_2d.Thm_Formalism_MainNotions_TwistedPlaces_lStar_pos
import Theorems.hex_ad.hex_78.Thm_Formalism_MainNotions_TwistedPlaces_lStar_mul_Den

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
theorem _root_.solution : L.sc.b / lStar L ≤ Den L := by
  have hb : 0 < L.sc.b := by
    rw [b_eq]
    exact Real.exp_pos _
  have hm : (1 : ℝ) ≤ D.R.m := m_ge_one D
  rw [div_le_iff₀ (lStar_pos L), mul_comm, lStar_mul_Den]
  nlinarith
end Formalism.MainNotions.TwistedPlaces
