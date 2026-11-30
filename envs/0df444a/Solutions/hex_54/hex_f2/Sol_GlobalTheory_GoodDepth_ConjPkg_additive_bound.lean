-- Prove2me | solution 1 for GlobalTheory.GoodDepth.ConjPkg.additive_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:37:30.024608+00:00
-- url     : https://prove2.me/submissions/b9e58e13-fd50-4f69-a16b-7090f17c1c81

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_09.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OddLevelBlockBoundAttainedStatement
import Definitions.hex_c4.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CharacterBlocksAttainBound
import Definitions.hex_0e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MonomialBlockSupplyBothTypingsStatement
import Definitions.hex_c6.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ComplexConjFrobeniusDepthContentBoundProof
import Theorems.hex_4a.hex_00.Thm_GlobalTheory_GoodDepth_ConjPkg_one_le_log
import Theorems.hex_f7.hex_47.Thm_GlobalTheory_GoodDepth_ConjPkg_logb_le_log
import Theorems.hex_66.hex_bd.Thm_Formalism_LatticeIndexTer_one_le_log
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral
open scoped BigOperators
open GlobalTheory GlobalTheory.GoodDepth GlobalTheory.GoodDepth.ConjPkg
namespace GlobalTheory.GoodDepth.ConjPkg
theorem _root_.solution (l n : ℕ) (hl : 5 ≤ l) (hn : 3 ≤ n) :
    (n : ℝ) * (Real.logb l n + 1) + 2 * n * (S0 l 1 n : ℝ) ≤ 900 * ((n : ℝ) ^ 3 * Real.log ((n : ℝ) + 1)) := by
  have hl' : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 1 ≤ Real.log ((n : ℝ) + 1) := one_le_log _ (by linarith)
  have h1 : Real.logb l n ≤ Real.log ((n : ℝ) + 1) :=
    (logb_le_log l hl _ (by linarith)).trans (Real.log_le_log (by linarith) (by linarith))
  have h2 : Real.logb l ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) := logb_le_log l hl _ (by linarith)
  have h2' : 0 ≤ Real.logb l ((n : ℝ) + 1) := Real.logb_nonneg (by linarith) (by linarith)
  set L := Real.log ((n : ℝ) + 1)
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hnL : 1 ≤ (n : ℝ) ^ 2 * L := by nlinarith
  have hnL' : L ≤ (n : ℝ) ^ 2 * L := by nlinarith
  have hS : (S0 l 1 n : ℝ) ≤ 449 * ((n : ℝ) ^ 2 * L) := by
    unfold S0
    have := Nat.ceil_lt_add_one (a := 64 * (n : ℝ) ^ 2 * (((1 : ℕ) : ℝ) + 3 + 3 * Real.logb l ((n : ℝ) + 1)))
      (by positivity)
    have h4 : 64 * (n : ℝ) ^ 2 * (((1 : ℕ) : ℝ) + 3 + 3 * Real.logb l ((n : ℝ) + 1)) ≤ 64 * (n : ℝ) ^ 2 * (7 * L) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      push_cast; linarith
    nlinarith
  have : Real.logb l n + 1 + 2 * (S0 l 1 n : ℝ) ≤ 900 * ((n : ℝ) ^ 2 * L) := by linarith
  calc _ = (n : ℝ) * (Real.logb l n + 1 + 2 * (S0 l 1 n : ℝ)) := by ring
    _ ≤ n * (900 * ((n : ℝ) ^ 2 * L)) := mul_le_mul_of_nonneg_left this (by linarith)
    _ = _ := by ring
end GlobalTheory.GoodDepth.ConjPkg
