-- Prove2me | solution 1 for GlobalTheory.GoodDepth.ConjPkg.place_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:39:41.086951+00:00
-- url     : https://prove2.me/submissions/02fac642-260f-4d18-adec-00dc8cc768e2

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_09.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OddLevelBlockBoundAttainedStatement
import Definitions.hex_c4.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CharacterBlocksAttainBound
import Definitions.hex_0e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MonomialBlockSupplyBothTypingsStatement
import Definitions.hex_c6.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ComplexConjFrobeniusDepthContentBoundProof
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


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
theorem _root_.solution (l n m S y u : ℕ) (hl : 5 ≤ l) (hn : 1 ≤ n) (hu : u ≤ (l + 1) * S) :
    RF.blockBd l n m 1 y + RF.chBd l n m u ≤
      Formalism.IncomingBounds.rho l * n * (((l + 1) * y + u : ℕ) : ℝ) + 4 * m * (((l + 1) * y + u : ℕ) : ℝ) / l +
        (n * (Real.logb l n + 1) + 2 * n * S) := by
  have hl' : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hu' : (u : ℝ) ≤ (l + 1) * S := by exact_mod_cast hu
  have hlog : 0 ≤ Real.logb l n := Real.logb_nonneg (by linarith) hn'
  have h1 : (0 : ℝ) < (l : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < (l : ℝ) + 1 := by linarith
  have h3 : (l : ℝ) ^ 2 - 1 = ((l : ℝ) - 1) * (l + 1) := by ring
  have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg _
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have hrho : 0 ≤ Formalism.IncomingBounds.rho l := by unfold Formalism.IncomingBounds.rho; rw [h3]; positivity
  have hb : RF.blockBd l n m 1 y ≤ Formalism.IncomingBounds.rho l * n * ((l + 1) * y) + n * (Real.logb l n + 1) +
      2 * m * ((l + 1) * y) / ((l : ℝ) - 1) := by
    unfold RF.blockBd
    split_ifs with h
    · positivity
    · apply le_of_eq
      unfold bdP Formalism.IncomingBounds.gam Formalism.IncomingBounds.rho
      rw [h3]
      field_simp
      ring
  have hc : RF.chBd l n m u ≤ 2 * n * S + m * u / ((l : ℝ) - 1) := by
    unfold RF.chBd Formalism.IncomingBounds.gam
    have : (u : ℝ) * (n * ((l : ℝ) / ((l : ℝ) ^ 2 - 1))) ≤ 2 * n * S := by
      calc (u : ℝ) * (n * ((l : ℝ) / ((l : ℝ) ^ 2 - 1)))
          ≤ ((l + 1) * S) * (n * ((l : ℝ) / ((l : ℝ) ^ 2 - 1))) := by
            apply mul_le_mul_of_nonneg_right hu'; rw [h3]; positivity
        _ = n * S * ((l : ℝ) / ((l : ℝ) - 1)) := by rw [h3]; field_simp
        _ ≤ n * S * 2 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_iff₀ h1]; linarith
        _ = _ := by ring
    have e : (u : ℝ) * (n * ((l : ℝ) / ((l : ℝ) ^ 2 - 1)) + m / ((l : ℝ) - 1)) =
        (u : ℝ) * (n * ((l : ℝ) / ((l : ℝ) ^ 2 - 1))) + m * u / ((l : ℝ) - 1) := by ring
    rw [e]; linarith
  have hd : 2 * m * ((l + 1) * y) / ((l : ℝ) - 1) + m * u / ((l : ℝ) - 1) ≤
      4 * m * ((l + 1) * y + u) / l := by
    have hi : 1 / ((l : ℝ) - 1) ≤ 2 / l := by
      rw [div_le_div_iff₀ h1 (by linarith)]; linarith
    calc 2 * m * ((l + 1) * y) / ((l : ℝ) - 1) + m * u / ((l : ℝ) - 1)
        = (2 * m * ((l + 1) * y) + m * u) * (1 / ((l : ℝ) - 1)) := by ring
      _ ≤ (2 * m * ((l + 1) * y) + 2 * m * u) * (2 / l) := by
          apply mul_le_mul _ hi (by positivity) (by positivity)
          nlinarith [mul_nonneg hm0 hu0]
      _ = _ := by ring
  have he : 0 ≤ Formalism.IncomingBounds.rho l * n * u := by positivity
  push_cast
  have e2 : Formalism.IncomingBounds.rho l * n * (((l : ℝ) + 1) * y + u) =
      Formalism.IncomingBounds.rho l * n * ((l + 1) * y) + Formalism.IncomingBounds.rho l * n * u := by ring
  rw [e2]
  linarith
end GlobalTheory.GoodDepth.ConjPkg
