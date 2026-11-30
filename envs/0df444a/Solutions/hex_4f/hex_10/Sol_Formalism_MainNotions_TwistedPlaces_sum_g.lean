-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.sum_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:15:28.468582+00:00
-- url     : https://prove2.me/submissions/94d2b198-0bad-4962-9983-09a13d360735

import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
import Definitions.hex_37.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExportBoundOfAdmissible
import Theorems.hex_66.hex_ac.Thm_Formalism_MainNotions_TwistedPlaces_xC_le_U
import Theorems.hex_af.hex_e9.Thm_Formalism_MainNotions_TwistedPlaces_one_le_U
import Theorems.hex_65.hex_d2.Thm_Formalism_MainNotions_TwistedPlaces_x_le_U
import Theorems.hex_af.hex_5f.Thm_Formalism_MainNotions_TwistedPlaces_eta_le_U
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d4.hex_12.Thm_Formalism_MainNotions_TwistedPlaces_k_ge_five
import Theorems.hex_e5.hex_d3.Thm_Formalism_MainNotions_TwistedPlaces_log_le_x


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
theorem _root_.solution (T : Finset ℕ) (hT : ∀ l ∈ T, l ∈ gset D) :
    ∑ l ∈ T, Real.log l * (C * L.sc.x ^ C * L.etaSz) ≤ 2 * (C + 1) ^ 2 * Ub L C ^ 18 := by
  have hU1 := one_le_U L hC P hPar hL
  set U := Ub L C with hUdef
  have hLg := (log_le_x L hC P hPar hL).trans (x_le_U L hC P hPar hL)
  obtain ⟨Y, hY1, -, hY3, hY4⟩ := P.g_Y
  have hY0 : 0 < Y := by
    have : 0 < ((D.R.k : ℝ) * L.sc.b) ^ 8 := by
      have := k_ge_five D; have := one_le_b L; positivity
    linarith
  have hCYL := hPar.2.1
  have hxC := xC_le_U L hC P hPar hL
  have he := eta_le_U L hC P hPar hL
  have hpt : ∀ l ∈ T, Real.log l * (C * L.sc.x ^ C * L.etaSz) ≤ (C + 1) ^ 2 * U ^ 3 := by
    intro l hl
    have hlg := hT l hl
    have hlog : Real.log l ≤ (C + 1) * U := by
      have hgl : ∀ i, Real.log (D.host.g i) ≤ (C + 1) * U := by
        intro i
        obtain ⟨h1, h2⟩ := hY4 i
        have hg0 : (0 : ℝ) < D.host.g i := lt_of_lt_of_le hY0 h1
        have := Real.log_le_log hg0 h2
        rw [Real.log_mul (by norm_num) hY0.ne'] at this
        have : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
        have : P.CYL * large₂ L ≤ C * large₂ L := mul_le_mul_of_nonneg_right hCYL (Lg_nonneg L)
        have hY3' : Real.log Y ≤ P.CYL * large₂ L := hY3
        nlinarith
      unfold gset at hlg
      rcases Finset.mem_insert.1 hlg with h | h
      · rw [h]; exact hgl 0
      · rw [Finset.mem_singleton.1 h]; exact hgl 1
    have h0 : 0 ≤ C * L.sc.x ^ C * L.etaSz := by
      have := Real.rpow_nonneg (x_pos L).le C; have := L.etaSz_pos; positivity
    have h1 : C * L.sc.x ^ C * L.etaSz ≤ (C + 1) * U ^ 2 := by
      have : L.sc.x ^ C * L.etaSz ≤ U * U := mul_le_mul hxC he L.etaSz_pos.le (by linarith)
      calc C * L.sc.x ^ C * L.etaSz = C * (L.sc.x ^ C * L.etaSz) := by ring
        _ ≤ (C + 1) * (U * U) := mul_le_mul (by linarith) this
            (mul_nonneg (Real.rpow_nonneg (x_pos L).le C) L.etaSz_pos.le) (by linarith)
        _ = (C + 1) * U ^ 2 := by ring
    calc Real.log l * (C * L.sc.x ^ C * L.etaSz) ≤ ((C + 1) * U) * ((C + 1) * U ^ 2) :=
          mul_le_mul hlog h1 h0 (mul_nonneg (by linarith) (by linarith))
      _ = (C + 1) ^ 2 * U ^ 3 := by ring
  have hcard : (T.card : ℝ) ≤ 2 := by
    have : T ⊆ gset D := hT
    have h1 := Finset.card_le_card this
    have h2 : (gset D).card ≤ 2 := by unfold gset; exact Finset.card_le_two
    exact_mod_cast h1.trans h2
  have hU3 : U ^ 3 ≤ U ^ 18 := pow_le_pow_right₀ hU1 (by norm_num)
  calc ∑ l ∈ T, Real.log l * (C * L.sc.x ^ C * L.etaSz) ≤ T.card • ((C + 1) ^ 2 * U ^ 3) :=
        Finset.sum_le_card_nsmul _ _ _ hpt
    _ = (T.card : ℝ) * ((C + 1) ^ 2 * U ^ 3) := by rw [nsmul_eq_mul]
    _ ≤ 2 * ((C + 1) ^ 2 * U ^ 18) := by
        apply mul_le_mul hcard _ (by positivity) (by norm_num)
        exact mul_le_mul_of_nonneg_left hU3 (by positivity)
    _ = 2 * (C + 1) ^ 2 * U ^ 18 := by ring
end Formalism.MainNotions.TwistedPlaces
