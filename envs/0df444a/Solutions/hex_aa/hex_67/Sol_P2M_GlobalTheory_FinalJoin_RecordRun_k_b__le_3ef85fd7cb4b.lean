-- Prove2me | solution 1 for P2M_GlobalTheory_FinalJoin_RecordRun_k_b__le_3ef85fd7cb4b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:43:40.13618+00:00
-- url     : https://prove2.me/submissions/4e0870a4-f927-411f-9654-1304cd34e959

import Mathlib
import Definitions.hex_56.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_ConclOfInputs4
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_25.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_N0LeNs
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NusOffLevel
import Definitions.hex_38.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DegreeWeightKappaLePageBound
import Definitions.hex_18.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulRowsScaledWeightLeKappaRows
import Definitions.hex_0b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPageRunRecord
import Theorems.hex_bd.hex_d7.Thm_P2M_GlobalTheory_FinalJoin_RecordRun_b__pos_d58e5895f9f1
import Theorems.hex_da.hex_5a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Rn_b_pos
import Theorems.hex_d3.hex_de.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_b_pos
import Theorems.hex_16.hex_ba.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_one_le_L


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinalJoin GlobalTheory.FinalJoin.RecordRun
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
open Formalism.MainNotions.Gaps.EtaleWeightGaps.Num GlobalTheory.RunJoin GlobalTheory.RunJoin.Inh GlobalTheory.RunJoin.InhAll GlobalTheory.FinalJoin
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} {j : ℕ}
namespace GlobalTheory.FinalJoin.RecordRun
theorem _root_.solution (P : ParameterChoice' D L) (hx : 3 ≤ L.sc.x) : (D.R.k : ℝ) * L.sc.b' ≤ L.sc.b := by
  have h := P.rbS
  have hk := P.k_ge_m2L
  have hb' := b'_pos L
  have hb := b_pos L
  have hS := L.Sc_pos
  have hd := L.thickDensity_pos
  have hd1 := L.thickDensity_le_one
  have hL := one_le_L L
  have hm : (2 : ℝ) ≤ D.R.m := by exact_mod_cast D.R.two_le_m
  have hkr : (D.R.k : ℝ) ≤ D.R.r := by
    have := D.R.two_le_m
    exact_mod_cast (by unfold Ranks.r; omega : D.R.k ≤ D.R.r)
  have hk0 : (0 : ℝ) ≤ D.R.k := Nat.cast_nonneg _
  have hlog : 1 ≤ Real.log L.sc.x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_three]
  have hA : (D.R.m : ℝ) ≤ LevelStarExponents.lA L := by
    unfold LevelStarExponents.lA
    rw [le_div_iff₀ (by positivity)]
    have e : L.sc.x ^ L.sc.eps = L.sc.L := rfl
    rw [e]
    calc (D.R.m : ℝ) * (D.R.m * L.de2) ≤ D.R.m * (D.R.m * 1) := by gcongr
      _ = (D.R.m : ℝ) ^ 2 * 1 := by ring
      _ ≤ (D.R.m : ℝ) ^ 2 * L.sc.L := by gcongr
      _ ≤ D.R.k * 1 := by linarith
      _ ≤ _ := by gcongr
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < D.R.m by linarith)
  calc (D.R.m : ℝ) * (D.R.k * L.sc.b') = D.R.k * L.sc.b' * 1 * D.R.m := by ring
    _ ≤ D.R.r * (L.sc.b' + L.Sc) * Real.log L.sc.x * LevelStarExponents.lA L := by gcongr; linarith
    _ ≤ L.de2 * D.R.m * L.sc.b := h
    _ ≤ 1 * D.R.m * L.sc.b := by gcongr
    _ = _ := by ring
end GlobalTheory.FinalJoin.RecordRun
