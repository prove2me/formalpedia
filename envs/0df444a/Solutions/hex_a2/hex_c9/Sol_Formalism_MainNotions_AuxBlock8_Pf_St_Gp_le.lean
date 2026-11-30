-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.St.Gp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:37:54.386429+00:00
-- url     : https://prove2.me/submissions/6f967f91-7662-4a62-a7a5-dfcc88fe8f9b

import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
import Definitions.hex_12.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_StarNum
import Theorems.hex_40.hex_8e.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_inv_delta1
import Theorems.hex_63.hex_aa.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_one_le_xpow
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
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St
namespace Formalism.MainNotions.AuxBlock8.Pf.St
theorem _root_.solution (s : Scale) (hx : Real.exp 1 ≤ s.x) :
    (Gp s : ℝ) ≤ cGE s.eps * Real.log s.x * s.x ^ (s.eps / 8) := by
  have he := s.eps_pos
  have hL : 1 ≤ Real.log s.x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hx
  have hy : 1 ≤ s.x ^ (s.eps / 8) := one_le_xpow s _ (by linarith)
  set r := rG s with hr
  set A : ℝ := (2 + 8 * s.eps + 3) * 10 ^ (6 * r + 1) with hA
  have hA0 : 0 ≤ A := mul_nonneg (by linarith) (by positivity)
  have hM : (orbitSmallMultiplicity r (hG s) s.x : ℝ) ≤ A * Real.log s.x + 1 := by
    unfold orbitSmallMultiplicity
    have harg : (hG s + 3) * Real.log s.x / (10 : ℝ) ^ (-((6 * r + 1 : ℕ) : ℤ)) =
        A * Real.log s.x := by
      rw [zpow_neg, zpow_natCast, div_inv_eq_mul, hA, hG]
      ring
    rw [harg]
    exact (Nat.ceil_lt_add_one (mul_nonneg hA0 (by linarith))).le
  have hE : (goodEll r s.delta1 : ℝ) ≤ (6 * (r : ℝ) + 1) * (2 * s.x ^ (s.eps / 8)) := by
    unfold goodEll goodU
    push_cast
    rw [inv_delta1]
    have hc := (Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ s.x ^ (s.eps / 8))).le
    have h6 : (0 : ℝ) ≤ 6 * (r : ℝ) + 1 := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) h6
  have hc : cGE s.eps = (A + 1 + 5) * (6 * (r : ℝ) + 1) * 2 := rfl
  unfold Gp goodG'
  push_cast
  have h1 : A * Real.log s.x + 1 + 5 ≤ (A + 1 + 5) * Real.log s.x := by nlinarith
  have h2 : 0 ≤ (6 * (r : ℝ) + 1) * (2 * s.x ^ (s.eps / 8)) := by positivity
  calc ((orbitSmallMultiplicity r (hG s) s.x : ℝ) + 5) * (goodEll r s.delta1 : ℝ)
      ≤ (A * Real.log s.x + 1 + 5) * ((6 * (r : ℝ) + 1) * (2 * s.x ^ (s.eps / 8))) := by
        gcongr
    _ ≤ ((A + 1 + 5) * Real.log s.x) * ((6 * (r : ℝ) + 1) * (2 * s.x ^ (s.eps / 8))) :=
        mul_le_mul_of_nonneg_right h1 h2
    _ = cGE s.eps * Real.log s.x * s.x ^ (s.eps / 8) := by rw [hc]; ring
end Formalism.MainNotions.AuxBlock8.Pf.St
