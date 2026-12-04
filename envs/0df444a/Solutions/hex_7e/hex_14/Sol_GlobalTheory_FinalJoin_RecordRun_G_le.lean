-- Prove2me | solution 1 for GlobalTheory.FinalJoin.RecordRun.G_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:07:43.582102+00:00
-- url     : https://prove2.me/submissions/a321c7ab-1891-4497-b097-97f88b6ff876

import Mathlib
import Definitions.hex_56.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_ConclOfInputs4
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_25.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_N0LeNs
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NusOffLevel
import Definitions.hex_38.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DegreeWeightKappaLePageBound
import Definitions.hex_18.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulRowsScaledWeightLeKappaRows
import Definitions.hex_0b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPageRunRecord
import Theorems.hex_7b.hex_d0.Thm_GlobalTheory_RunNuTest_dim_eq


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
theorem _root_.solution (T : ParamsT D L P) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) :
    ((Tp D j T.TO * (Tp D j T.TO + 2 * D.R.r) : ℕ) : ℝ) ≤ LevelStarExponents.h0 L ∧
    ((Tp D j T.TO * (Tp D j T.TO + 2 * D.R.r) : ℕ) : ℝ) ≤ (D.s.Del : ℝ) := by
  unfold Tp
  rw [GlobalTheory.RunNuTest.dim_eq T h1 h2]
  push_cast
  have a1 : 40 * ((T.Dp : ℝ) + 2) ≤ T.TO := by exact_mod_cast T.TO_40
  have a2 : 2 * (D.R.r : ℝ) ≤ T.TO := by
    have := T.TO_nW
    exact_mod_cast (by omega : 2 * D.R.r ≤ T.TO)
  have a3 : (0 : ℝ) ≤ T.Dp := Nat.cast_nonneg _
  have a4 : (0 : ℝ) ≤ D.R.r := Nat.cast_nonneg _
  have a5 : (0 : ℝ) ≤ D.R.t := Nat.cast_nonneg _
  constructor
  · have := T.heightBound_ge_order_sq
    calc ((T.TO : ℝ) + T.Dp + 2) * ((T.TO : ℝ) + T.Dp + 2 + 2 * D.R.r) ≤ (3 / 2 * T.TO) * (5 / 2 * T.TO) := by
          gcongr <;> linarith
      _ ≤ _ := by nlinarith [sq_nonneg (T.TO : ℝ)]
  · refine le_trans ?_ T.Del_gap
    have : D.R.r ≤ D.R.N D.R.m := by
      unfold Ranks.r Ranks.N
      have : D.R.m * 1 ≤ D.R.m * (D.R.t + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    gcongr
end GlobalTheory.FinalJoin.RecordRun
