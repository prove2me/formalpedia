-- Prove2me | solution 1 for GlobalTheory.SepPer.pays_of_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:08:12.788486+00:00
-- url     : https://prove2.me/submissions/8a8c9043-33af-455d-8165-7f25cd22d59f

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Definitions.hex_5b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridDepthPaysEveryLoss
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SepPer
namespace GlobalTheory.SepPer
theorem _root_.solution {Q Y n N : ℝ} {fN mN : ℕ} (hQ : 0 ≤ Q) (hY : 1 ≤ Y) (hn : 0 ≤ n) (hm : mN ≠ 0) (hN : 0 < N)
    (hmain : Real.log 2 + (Q + (6 * n + 9) * fN) + fN * (Real.log 2 + mN * (Real.log 2 + Q + Real.log Y)) ≤
      Real.log N / 2) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 2 ∧ Real.exp Q * (Y * (2 * s) ^ ((1 : ℝ) / mN)) ≤ 1 / 2 ∧
      2 * Real.exp (Q + (6 * n + 9) * fN) ≤ s ^ fN * Real.sqrt N ∧ 1 < s ^ fN * Real.sqrt N := by
  have hE : 1 ≤ Real.exp Q := Real.one_le_exp hQ
  set X := 2 * Real.exp Q * Y with hXdef
  have hX : 2 ≤ X := by nlinarith
  have hX0 : 0 < X := by linarith
  have hXm : 1 ≤ X ^ mN := one_le_pow₀ (by linarith)
  have hlX : Real.log X = Real.log 2 + Q + Real.log Y := by
    rw [hXdef, Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) (Real.exp_pos Q).ne',
      Real.log_exp]
  have hs0 : 0 < (X ^ mN)⁻¹ / 2 := by positivity
  have hls : Real.log ((X ^ mN)⁻¹ / 2) = -(mN * Real.log X) - Real.log 2 := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_inv, Real.log_pow]
  have hA : 2 * Real.exp (Q + (6 * n + 9) * fN) ≤ ((X ^ mN)⁻¹ / 2) ^ fN * Real.sqrt N := by
    have h1 : 0 < 2 * Real.exp (Q + (6 * n + 9) * fN) := by positivity
    have h2 : 0 < ((X ^ mN)⁻¹ / 2) ^ fN * Real.sqrt N := mul_pos (pow_pos hs0 _) (Real.sqrt_pos.2 hN)
    rw [← Real.log_le_log_iff h1 h2, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (pow_pos hs0 _).ne' (Real.sqrt_pos.2 hN).ne', Real.log_pow, Real.log_sqrt hN.le, hls, hlX]
    nlinarith
  refine ⟨(X ^ mN)⁻¹ / 2, hs0, ?_, ?_, hA, ?_⟩
  · have : (X ^ mN)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hXm
    linarith
  · have e1 : 2 * ((X ^ mN)⁻¹ / 2) = (X ^ mN)⁻¹ := by ring
    rw [e1, Real.inv_rpow (by positivity), one_div, Real.pow_rpow_inv_natCast hX0.le hm, hXdef]
    apply le_of_eq
    field_simp
  · have : 1 ≤ Real.exp (Q + (6 * n + 9) * fN) := Real.one_le_exp (by positivity)
    linarith
end GlobalTheory.SepPer
