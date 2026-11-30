-- Prove2me | solution 1 for GlobalTheory.Survey.CongruenceBoundParameters.two_lStar_lt_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:59:15.112799+00:00
-- url     : https://prove2.me/submissions/e0e453ea-01ad-45e8-b5f6-48fc19b284b8

import Mathlib
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_d7.hex_92.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_CongruenceBoundParameters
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory.IndefiniteRowSideFullHecke.BaseSizes
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.CongruenceBoundParameters
namespace GlobalTheory.Survey.CongruenceBoundParameters
theorem _root_.solution {D : D7} (L : SizeData₂ D) : 2 * LevelStarExponents.lStar L < Real.exp L.sc.L := by
  have hm : (2 : ℝ) ≤ D.R.m := by exact_mod_cast D.R.two_le_m
  have ht : 3 * (D.R.m : ℝ) < D.R.t := by exact_mod_cast D.R.three_m_lt_t
  have hn1 : (1 : ℝ) ≤ D.R.n := by exact_mod_cast (show 1 ≤ D.R.n from D.R.ord_pos)
  have hL : 1 ≤ L.sc.L := Real.one_le_rpow L.sc.one_lt_alt.le L.sc.eps_pos.le
  have hb : 0 < L.sc.b := Real.exp_pos _
  have hS := L.Sc_pos
  have hN : (0 : ℝ) ≤ (D.R.N D.R.m : ℝ) := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ (D.R.k : ℝ) := Nat.cast_nonneg _
  have hA : (D.R.t : ℝ) ≤ (D.R.n : ℝ) * (D.R.t : ℝ) ^ 2 * ((D.R.N D.R.m : ℝ) + D.R.t) * L.sc.L ^ 2 := by
    have a1 : (1 : ℝ) ≤ (D.R.n : ℝ) * (D.R.t : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hn1 (by nlinarith)
    have a2 : (1 : ℝ) ≤ L.sc.L ^ 2 := by nlinarith
    have a3 : (D.R.t : ℝ) ≤ (D.R.n : ℝ) * (D.R.t : ℝ) ^ 2 * ((D.R.N D.R.m : ℝ) + D.R.t) := by nlinarith
    nlinarith
  have hB : (0 : ℝ) ≤ (D.R.k : ℝ) * (D.R.n : ℝ) ^ 2 * (L.Sc + D.R.t + L.sc.L) := by positivity
  change 2 * LevelStarExponents.lStar L < L.sc.b
  unfold LevelStarExponents.lStar
  rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
  nlinarith
end GlobalTheory.Survey.CongruenceBoundParameters
