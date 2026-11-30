-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfConjCharts.gen_mm_pw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:04:44.417653+00:00
-- url     : https://prove2.me/submissions/6c7d0a5a-529a-44ae-ae71-e31b57e47cbf

import Definitions.hex_be.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_PowerSeriesFrobeniusCongruence
import Definitions.hex_87.hex_b2.Def_Formalism_LocalToGlobal_CharacterGerms_SubstSubst
import Definitions.hex_54.hex_ce.Def_Formalism_SharpRestriction_GrowthBounds_GenIntSPsubst
import Theorems.hex_ee.hex_96.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_gen_mm_zero
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_a4.hex_8b.Thm_Formalism_L2_FormalSeriesBounds_coeff_subst_X_pow
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.SelfConjCharts
variable {C : Type} [Field C]
variable {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.SelfConjCharts
theorem _root_.solution {N : ℕ} (hN : 0 < N) {f : PowerSeries C} (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : V.MM (PowerSeries.coeff 1 f)) (m : ℕ) (hm : m ≤ N) :
    V.MM (PowerSeries.coeff m (PowerSeries.subst ((PowerSeries.X : PowerSeries C) ^ N) f)) := by
  rw [_root_.PowerSeries.coeff_subst_X_pow (by omega)]
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have hk : k ≤ 1 := by
      by_contra h
      have : N * 2 ≤ N * k := Nat.mul_le_mul_left N (by omega)
      omega
    rw [Nat.mul_div_cancel_left k hN]
    interval_cases k
    · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hf0, gen_mm_zero]
    · simpa using hf1
  · exact gen_mm_zero
end Formalism.L2.FormalSeriesBounds.SelfConjCharts
