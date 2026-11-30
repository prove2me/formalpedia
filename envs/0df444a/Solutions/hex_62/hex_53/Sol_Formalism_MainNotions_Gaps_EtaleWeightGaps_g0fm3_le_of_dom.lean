-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.g0fm3_le_of_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:01:58.884069+00:00
-- url     : https://prove2.me/submissions/c9661291-7d4e-451d-97ad-83d9aa3dae1f

import Definitions.hex_a2.hex_10.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_CombBound4Of
import Definitions.hex_f3.hex_67.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PvsDimYPos
import Definitions.hex_b0.hex_cc.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroSplitOfLocalAndSum
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_81.hex_2d.Def_Formalism_LocalRingCardinality_FourthPowerRankLeNF
import Definitions.hex_1f.hex_2c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LiftIndexPowFourLeDegree
import Theorems.hex_a1.hex_e8.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_lift_index_pow_four_le_degree
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a9.hex_fb.Thm_Formalism_MainNotions_WeightFamilies_one_le_zBase


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution {large₂ : SizeData₂ D} {K : KAdm} {H : KHyp} {Ch Ah Cq Aq C2 A2 CR : ℝ} {j nW : ℕ}
    (hPg : PageAt large₂ C2 A2) (ht : TieC K H Ch Ah Cq Aq C2 A2 CR) (hd : DomAt D large₂ j nW H.C1) :
    (g0 D : ℝ) * D.R.f * (D.R.m : ℝ) ^ 3 ≤ WeightFamilies.PPv D large₂ C2 A2 ^ 2 := by
  have hC : 1000 ≤ C2 := ht.1 ▸ hd.1
  have hA : 12 ≤ A2 := ht.2.2.2.2.2.2.2.1
  have hZ1 : 1 ≤ zBase large₂ := WeightFamilies.one_le_zBase large₂
  have hZA : zBase large₂ ≤ zBase large₂ ^ A2 := by
    calc zBase large₂ = zBase large₂ ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ zBase large₂ ^ A2 := Real.rpow_le_rpow_of_exponent_le hZ1 (by linarith)
  have hL : 1 ≤ large₂.sc.L := by
    unfold Scale.L; exact Real.one_le_rpow large₂.sc.one_lt_alt.le large₂.sc.eps_pos.le
  have hfr : (D.R.f : ℝ) * D.R.r ≤ zBase large₂ := by
    unfold zBase
    exact le_mul_of_one_le_right (by positivity) hL
  have hm1 : (1 : ℝ) ≤ (D.R.m : ℝ) := by
    have : 1 ≤ D.R.m := by have := D.R.two_le_m; omega
    exact_mod_cast this
  have hr1 : (1 : ℝ) ≤ (D.R.r : ℝ) := by
    have : 1 ≤ D.R.r := by unfold Ranks.r; have := D.R.two_le_m; omega
    exact_mod_cast this
  have hm3 : (D.R.m : ℝ) ^ 3 ≤ (D.R.f : ℝ) :=
    le_trans (pow_le_pow_right₀ hm1 (by norm_num)) (lift_index_pow_four_le_degree hPg)
  have hg : (g0 D : ℝ) = 1250 * (D.R.r : ℝ) := by unfold g0; push_cast; norm_num
  have a1 : (D.R.r : ℝ) * D.R.f * (D.R.m : ℝ) ^ 3 ≤ ((D.R.f : ℝ) * D.R.r) ^ 2 := by
    calc (D.R.r : ℝ) * D.R.f * (D.R.m : ℝ) ^ 3 ≤ (D.R.r : ℝ) * D.R.f * D.R.f :=
          mul_le_mul_of_nonneg_left hm3 (by positivity)
      _ = (D.R.f : ℝ) ^ 2 * D.R.r * 1 := by ring
      _ ≤ (D.R.f : ℝ) ^ 2 * D.R.r * D.R.r := mul_le_mul_of_nonneg_left hr1 (by positivity)
      _ = ((D.R.f : ℝ) * D.R.r) ^ 2 := by ring
  have a2 : ((D.R.f : ℝ) * D.R.r) ^ 2 ≤ zBase large₂ ^ 2 := pow_le_pow_left₀ (by positivity) hfr 2
  have a3 : 1000 * zBase large₂ ≤ C2 * zBase large₂ ^ A2 := mul_le_mul hC hZA (by linarith) (by linarith)
  have a4 : (1000 * zBase large₂) ^ 2 ≤ (C2 * zBase large₂ ^ A2) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) (by linarith)) a3 2
  have a5 : 0 ≤ zBase large₂ ^ 2 := sq_nonneg _
  unfold WeightFamilies.PPv
  rw [hg]
  calc 1250 * (D.R.r : ℝ) * D.R.f * (D.R.m : ℝ) ^ 3 = 1250 * ((D.R.r : ℝ) * D.R.f * (D.R.m : ℝ) ^ 3) := by ring
    _ ≤ 1250 * zBase large₂ ^ 2 := by linarith
    _ ≤ (1000 * zBase large₂) ^ 2 := by rw [mul_pow]; linarith
    _ ≤ (C2 * zBase large₂ ^ A2) ^ 2 := a4
end Formalism.MainNotions.Gaps.EtaleWeightGaps
