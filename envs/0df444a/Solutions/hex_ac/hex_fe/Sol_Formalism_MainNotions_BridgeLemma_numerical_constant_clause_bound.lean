-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.numerical_constant_clause_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:25:55.177083+00:00
-- url     : https://prove2.me/submissions/26fc0089-6c10-48f2-902c-fb8aaadf0f26

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt Formalism.FourierDecayAlt Finset
open scoped ENNReal
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (r m : ℕ) (hm : m = 2 * r + 2) (b L V g T T' Cl Cg CS C : ℝ) (hb : b = Real.exp L) (hL : 1 ≤ L)
    (hV1 : 1 ≤ V) (hV : Real.log V ≤ L / Cl) (hg1 : 1 ≤ g) (hg : g ≤ b ^ (2 * Cg)) (hT : 1 ≤ T) (hT' : 1 ≤ T')
    (hC : CS + 1 + (1 / Cl + 2 * Cg) / 2 ≤ C) :
    Real.exp 1 * (V * g) ^ ((r + 1) * (2 * r + 1)) * b ^ (CS * (m : ℝ) ^ 2) ≤
      T * T' * V ^ (((m : ℝ) - 1) / 2) * b ^ (C * (m : ℝ) ^ 2) := by
  have hb1 : 1 < b := by rw [hb]; exact Real.one_lt_exp_iff.2 (by linarith)
  have hb0 : 0 < b := by linarith
  have hV0 : 0 < V := by linarith
  have hVb : V ≤ b ^ (1 / Cl) := by
    rw [hb, ← Real.exp_mul, ← Real.exp_log hV0]
    apply Real.exp_le_exp.2
    calc Real.log V ≤ L / Cl := hV
      _ = L * (1 / Cl) := by ring
  set E : ℝ := 1 / Cl + 2 * Cg with hE
  have hVg : V * g ≤ b ^ E := by
    rw [hE, Real.rpow_add hb0]
    exact mul_le_mul hVb hg (by linarith) (by positivity)
  have hVg1 : 1 ≤ V * g := by nlinarith
  have hE0 : 0 ≤ E := by
    by_contra h
    have := Real.rpow_lt_one_of_one_lt_of_neg hb1 (not_le.1 h)
    linarith
  have hmR : (m : ℝ) = 2 * (r : ℝ) + 2 := by rw [hm]; push_cast; ring
  have hq : (((r + 1) * (2 * r + 1) : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 / 2 := by
    rw [hmR]; push_cast
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
    rw [hmR]
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith
  have h1 : (V * g) ^ ((r + 1) * (2 * r + 1)) ≤ b ^ (E * ((m : ℝ) ^ 2 / 2)) := by
    calc (V * g) ^ ((r + 1) * (2 * r + 1)) ≤ (b ^ E) ^ ((r + 1) * (2 * r + 1)) :=
          pow_le_pow_left₀ (by linarith) hVg _
      _ = b ^ (E * (((r + 1) * (2 * r + 1) : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
      _ ≤ b ^ (E * ((m : ℝ) ^ 2 / 2)) :=
          Real.rpow_le_rpow_of_exponent_le hb1.le (mul_le_mul_of_nonneg_left hq hE0)
  have h2 : Real.exp 1 ≤ b ^ ((m : ℝ) ^ 2) := by
    calc Real.exp 1 ≤ b := by rw [hb]; exact Real.exp_le_exp.2 hL
      _ = b ^ (1 : ℝ) := (Real.rpow_one b).symm
      _ ≤ b ^ ((m : ℝ) ^ 2) := Real.rpow_le_rpow_of_exponent_le hb1.le hm1
  have h3 : 1 ≤ V ^ (((m : ℝ) - 1) / 2) := by
    apply Real.one_le_rpow hV1
    rw [hmR]
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith
  have h4 : b ^ ((m : ℝ) ^ 2) * b ^ (E * ((m : ℝ) ^ 2 / 2)) * b ^ (CS * (m : ℝ) ^ 2) ≤ b ^ (C * (m : ℝ) ^ 2) := by
    rw [← Real.rpow_add hb0, ← Real.rpow_add hb0]
    apply Real.rpow_le_rpow_of_exponent_le hb1.le
    have : (CS + 1 + E / 2) * (m : ℝ) ^ 2 ≤ C * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hC (by positivity)
    linarith
  have hB : 0 < b ^ (C * (m : ℝ) ^ 2) := by positivity
  calc Real.exp 1 * (V * g) ^ ((r + 1) * (2 * r + 1)) * b ^ (CS * (m : ℝ) ^ 2)
      ≤ b ^ ((m : ℝ) ^ 2) * b ^ (E * ((m : ℝ) ^ 2 / 2)) * b ^ (CS * (m : ℝ) ^ 2) := by gcongr
    _ ≤ b ^ (C * (m : ℝ) ^ 2) := h4
    _ = 1 * 1 * 1 * b ^ (C * (m : ℝ) ^ 2) := by ring
    _ ≤ T * T' * V ^ (((m : ℝ) - 1) / 2) * b ^ (C * (m : ℝ) ^ 2) := by gcongr
end Formalism.MainNotions.BridgeLemma
