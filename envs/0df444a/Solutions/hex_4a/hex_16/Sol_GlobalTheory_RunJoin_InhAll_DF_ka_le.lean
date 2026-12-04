-- Prove2me | solution 1 for GlobalTheory.RunJoin.InhAll.DF_ka_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:17:44.917025+00:00
-- url     : https://prove2.me/submissions/15bf369c-afdf-4035-9120-14da79064fca

import Mathlib
import Definitions.hex_2d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PageOKRun
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
import Definitions.hex_25.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_N0LeNs
import Theorems.hex_f2.hex_9f.Thm_GlobalTheory_RunJoin_InhAll_DF_twoW_le
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.RunJoin GlobalTheory.RunJoin.InhAll
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Num GlobalTheory.RunJoin GlobalTheory.RunJoin.Inh
open GlobalTheory.Survey.NumericBoundConstants
variable {D : D7} {j : ℕ}
variable (X : RunN D) (j)
variable {j}
namespace GlobalTheory.RunJoin.InhAll
theorem _root_.solution (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) :
    (DF (ka j X) : ℝ) ≤ (D.R.f : ℝ) * D.R.r * ((X.kl : ℝ) + D.R.r * ((X.Tq : ℝ) * X.Q)) := by
  have hl : X.Tq * X.Q0 ≤ X.kl := Nat.le_add_left (X.Tq * X.Q0) ((Dm D + 2) * X.nW + 2 * D.R.r)
  refine (DF_twoW_le (g := X.Tq * X.Q - 2) (n := D.R.nV) h1 h2 X.nV_even hl).trans ?_
  have hg : ((X.Tq * X.Q - 2 : ℕ) : ℝ) ≤ (X.Tq : ℝ) * X.Q := by
    have : X.Tq * X.Q - 2 ≤ X.Tq * X.Q := Nat.sub_le _ _
    exact_mod_cast this
  have hfr : (0 : ℝ) ≤ (D.R.f : ℝ) * D.R.r := by positivity
  have hr : (0 : ℝ) ≤ D.R.r := by positivity
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg hr)) hfr
end GlobalTheory.RunJoin.InhAll
