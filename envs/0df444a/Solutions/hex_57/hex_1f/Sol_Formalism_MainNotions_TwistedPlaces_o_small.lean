-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.o_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:52:56.635223+00:00
-- url     : https://prove2.me/submissions/4d1dba1b-0a2b-43e1-b000-93af157ba56d

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_42.hex_24.Thm_Formalism_MainNotions_TwistedPlaces_log_x_ge_one
import Theorems.hex_fa.hex_06.Thm_Formalism_HC_Frame_exponent_eq_index_mul_cyclic_order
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
theorem _root_.solution : (1 : ℝ) ≤ D.R.o ∧ 4 * (D.R.o : ℝ) ^ 2 ≤ L.sc.x ^ L.sc.eps := by
  have h1 : (1 : ℝ) ≤ D.R.o := by
    have h := D.R.toFrame.exponent_eq_index_mul_cyclic_order
    have hp := D.R.ord_pos
    have : 1 ≤ D.R.o := Nat.pos_of_ne_zero fun e => by rw [e] at h; omega
    exact_mod_cast this
  refine ⟨h1, ?_⟩
  have hx := L.sc.one_lt_alt.le
  have hx0 := x_pos L
  set s := L.sc.x ^ (L.sc.eps / 2) with hs
  have hss : L.sc.x ^ L.sc.eps = s ^ 2 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
  have ho2 : (D.R.o : ℝ) ^ 2 ≤ s := by
    calc (D.R.o : ℝ) ^ 2 ≤ (L.sc.x ^ (L.sc.eps / 100)) ^ 2 := pow_le_pow_left₀ (by linarith) L.o_tie 2
      _ = L.sc.x ^ (L.sc.eps / 100 * 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
      _ ≤ s := Real.rpow_le_rpow_of_exponent_le hx (by linarith [L.sc.eps_pos])
  have hs0 : 0 ≤ s := Real.rpow_nonneg hx0.le _
  have hlx := log_x_ge_one L hC P hPar hL
  have h16 : (16 : ℝ) ≤ s ^ 2 := by
    have h9 : (9 : ℝ) ≤ (C + 3) ^ 2 := by nlinarith
    have h4 : (4 : ℝ) ≤ (1 + Real.log L.sc.x) ^ 2 := by nlinarith
    have := hL.lg
    nlinarith
  have h4 : 4 ≤ s := by nlinarith
  rw [hss]; nlinarith
end Formalism.MainNotions.TwistedPlaces
