-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.sum_23
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:24:08.549657+00:00
-- url     : https://prove2.me/submissions/f51e2b5d-1617-43b7-ad5d-ced0ab57798a

import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
import Definitions.hex_37.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExportBoundOfAdmissible
import Theorems.hex_66.hex_ac.Thm_Formalism_MainNotions_TwistedPlaces_xC_le_U
import Theorems.hex_af.hex_e9.Thm_Formalism_MainNotions_TwistedPlaces_one_le_U
import Theorems.hex_65.hex_d2.Thm_Formalism_MainNotions_TwistedPlaces_x_le_U
import Theorems.hex_7b.hex_3d.Thm_Formalism_MainNotions_TwistedPlaces_U_pow_eighteen_le_b
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_e5.hex_d3.Thm_Formalism_MainNotions_TwistedPlaces_log_le_x
import Theorems.hex_2a.hex_09.Thm_Formalism_MainNotions_TwistedPlaces_m_ge_one
import Theorems.hex_86.hex_49.Thm_Formalism_MainNotions_TwistedPlaces_m_le_f
import Theorems.hex_9d.hex_e7.Thm_Formalism_MainNotions_TwistedPlaces_n_le
import Theorems.hex_ad.hex_42.Thm_UpperTheory_SmallSum_sum_row_small_le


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
theorem _root_.solution (T : Finset ℕ) (hT : ∀ l ∈ T, l ∈ D.host.small ∨ l = 3) :
    ∑ l ∈ T, Real.log l * (C * D.R.f * D.R.m * L.sc.b * Real.log L.sc.x + C * L.sc.x ^ C * (large₂ L) ^ 2) ≤
      8 * C * D.R.f * D.R.m * L.sc.b * large₂ L ^ 2 := by
  have hm := m_ge_one D
  have hf1 : (1 : ℝ) ≤ D.R.f := (m_ge_one D).trans (m_le_f D)
  have hfm : (1 : ℝ) ≤ D.R.f * D.R.m := by nlinarith
  have hU1 := one_le_U L hC P hPar hL
  have hb : L.sc.x ^ C * large₂ L ≤ L.sc.b := by
    have h1 := xC_le_U L hC P hPar hL
    have h2 := (log_le_x L hC P hPar hL).trans (x_le_U L hC P hPar hL)
    have h3 : L.sc.x ^ C * large₂ L ≤ Ub L C * Ub L C := mul_le_mul h1 h2 (Lg_nonneg L) (by linarith)
    have h4 : Ub L C ^ 2 ≤ Ub L C ^ 18 := pow_le_pow_right₀ hU1 (by norm_num)
    have := U_pow_eighteen_le_b L hC P hPar hL
    nlinarith
  have h := UpperTheory.SmallSum.sum_row_small_le (L := large₂ L) (fm := (D.R.f : ℝ) * D.R.m) D.host.QS_pos.ne' D.host.QS_le
    L.sc.one_lt_alt.le hC (n_le L hC P hPar hL) hL.lg hb hfm T hT
  calc _ = ∑ l ∈ T, Real.log l * (C * ((D.R.f : ℝ) * D.R.m) * L.sc.b * Real.log L.sc.x + C * L.sc.x ^ C * large₂ L ^ 2) :=
        Finset.sum_congr rfl fun l _ => by ring
    _ ≤ _ := h
    _ = _ := by ring
end Formalism.MainNotions.TwistedPlaces
