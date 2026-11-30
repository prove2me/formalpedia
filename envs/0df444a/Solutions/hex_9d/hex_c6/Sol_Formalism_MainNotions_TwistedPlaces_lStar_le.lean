-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.lStar_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:36:59.884961+00:00
-- url     : https://prove2.me/submissions/4570646c-111a-427e-a709-1ecf99267d66

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_2a.hex_09.Thm_Formalism_MainNotions_TwistedPlaces_m_ge_one
import Theorems.hex_a7.hex_d6.Thm_Formalism_MainNotions_TwistedPlaces_m_le_k
import Theorems.hex_b5.hex_48.Thm_Formalism_MainNotions_TwistedPlaces_n_ge_one
import Theorems.hex_d8.hex_2a.Thm_Formalism_MainNotions_TwistedPlaces_L_ge_one
import Theorems.hex_bc.hex_6e.Thm_Formalism_MainNotions_TwistedPlaces_Den_ge
import Theorems.hex_d3.hex_2d.Thm_Formalism_MainNotions_TwistedPlaces_lStar_pos
import Theorems.hex_ad.hex_78.Thm_Formalism_MainNotions_TwistedPlaces_lStar_mul_Den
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
theorem _root_.solution : lStar L ≤ L.sc.b / large₂ L := by
  have hLg : (1 : ℝ) ≤ large₂ L := L_ge_one L
  have hDg := Den_ge L
  have hm : (1 : ℝ) ≤ D.R.m := m_ge_one D
  have hmk : (D.R.m : ℝ) ≤ D.R.k := m_le_k D
  have hn : (1 : ℝ) ≤ D.R.n := n_ge_one D
  have hs := lStar_pos L
  have hmul := lStar_mul_Den L
  have hn2 : (1 : ℝ) ≤ (D.R.n : ℝ) ^ 2 := by nlinarith
  have hkk : (D.R.k : ℝ) ≤ D.R.k * (D.R.n : ℝ) ^ 2 := le_mul_of_one_le_right (by linarith) hn2
  have hkn : (D.R.m : ℝ) ≤ D.R.k * (D.R.n : ℝ) ^ 2 := by linarith
  have h2 : lStar L * (D.R.m * large₂ L) ≤ lStar L * Den L := by
    apply mul_le_mul_of_nonneg_left _ hs.le
    calc (D.R.m : ℝ) * large₂ L ≤ D.R.k * (D.R.n : ℝ) ^ 2 * large₂ L :=
          mul_le_mul_of_nonneg_right hkn (by linarith)
      _ ≤ Den L := hDg
  rw [hmul] at h2
  rw [le_div_iff₀ (by linarith)]
  have h3 : (D.R.m : ℝ) * (lStar L * large₂ L) ≤ D.R.m * L.sc.b := by nlinarith
  exact le_of_mul_le_mul_left h3 (by linarith)
end Formalism.MainNotions.TwistedPlaces
