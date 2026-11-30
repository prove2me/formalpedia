-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.r_div_lA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:28:46.999336+00:00
-- url     : https://prove2.me/submissions/03ff60d1-c6d4-4795-8f69-5d4bae538fcd

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_2a.hex_09.Thm_Formalism_MainNotions_TwistedPlaces_m_ge_one
import Theorems.hex_2a.hex_51.Thm_Formalism_MainNotions_TwistedPlaces_r_le_two_k
import Theorems.hex_d8.hex_2a.Thm_Formalism_MainNotions_TwistedPlaces_L_ge_one
import Theorems.hex_45.hex_34.Thm_Formalism_MainNotions_TwistedPlaces_lA_eq
import Theorems.hex_3a.hex_e1.Thm_Formalism_MainNotions_TwistedPlaces_lA_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution : (D.R.r : ℝ) / lA L ≤ 2 * D.R.m / large₂ L := by
  have hLg := L_ge_one L
  have hd := L.thickDensity_pos
  have hd1 := L.thickDensity_le_one
  have hm : (1 : ℝ) ≤ D.R.m := m_ge_one D
  have hr : (D.R.r : ℝ) ≤ 2 * D.R.k := r_le_two_k D
  have hpos := lA_pos L
  have hm0 : (D.R.m : ℝ) ≠ 0 := by positivity
  have hd0 : L.de2 ≠ 0 := hd.ne'
  have heq : lA L * (D.R.m * L.de2) = D.R.k * large₂ L := by
    rw [lA_eq]
    field_simp
  have h1 : D.R.k * large₂ L ≤ D.R.m * lA L := by
    nlinarith [mul_le_mul_of_nonneg_left hd1 (mul_nonneg (by linarith : (0 : ℝ) ≤ D.R.m) hpos.le)]
  rw [le_div_iff₀ (by linarith), div_mul_eq_mul_div, div_le_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_right hr (by linarith : (0 : ℝ) ≤ large₂ L)]
end Formalism.MainNotions.TwistedPlaces
