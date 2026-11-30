-- Prove2me | solution 1 for P2M_Formalism_MainNotions_TwistedPlaces_band_w___2ec3a6b314de
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:47:04.304127+00:00
-- url     : https://prove2.me/submissions/bb93c824-9c3e-47cf-a0f5-14aa7e33dc7d

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_d5.hex_5a.Thm_Formalism_MainNotions_TwistedPlaces_etaP_le
import Theorems.hex_43.hex_f0.Thm_Formalism_MainNotions_TwistedPlaces_band_small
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
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution {l : ℕ} (hl : 2 * C ≤ l) (hl1 : 1 ≤ l) (hb : bandI L C l = 1) :
    L.sc.w'' D.R.n ≤ 4 * L.sc.b / l := by
  classical
  unfold bandI at hb
  split_ifs at hb with hs
  · obtain ⟨s, hs1, hs2, hs3⟩ := hs
    have hbs := band_small L hC P hPar hL
    have he := etaP_le L P
    have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
    have hb0 := one_le_b L
    have h1 := (abs_le.1 hs3).2

    have h2 : C * ((l : ℝ) * eta₃ L + l * L.Sc + l * large₂ L) ≤ l * s / 8 := by
      have : C * (eta₃ L + L.Sc + large₂ L) ≤ s / 8 := by
        have : C * (eta₃ L + L.Sc + large₂ L) ≤ C * (4 * L.etaSz + L.Sc + large₂ L) :=
          mul_le_mul_of_nonneg_left (by linarith) hC.le
        linarith
      have := mul_le_mul_of_nonneg_left this hl0.le
      nlinarith
    have h3 : C * (L.sc.b / l) ≤ L.sc.b / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ hl0 (by norm_num)]
      nlinarith
    have h4 : C * s ≤ l * s / 2 := by
      have hs0 : 0 ≤ s := le_trans (w''_nonneg L) hs1
      nlinarith
    have h5 : (l : ℝ) * s ≤ 4 * L.sc.b := by nlinarith
    rw [le_div_iff₀ hl0]
    nlinarith
  · norm_num at hb
end Formalism.MainNotions.TwistedPlaces
