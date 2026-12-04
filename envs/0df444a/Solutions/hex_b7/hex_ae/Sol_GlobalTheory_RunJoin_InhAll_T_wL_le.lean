-- Prove2me | solution 1 for GlobalTheory.RunJoin.InhAll.T_wL_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:57:17.083028+00:00
-- url     : https://prove2.me/submissions/1eee32a4-dd5e-41f0-9bff-d0de4e3ee3ab

import Mathlib
import Definitions.hex_2d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PageOKRun
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
import Definitions.hex_25.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_N0LeNs
import Theorems.hex_16.hex_74.Thm_GlobalTheory_RunJoin_InhAll_one_le_mu
import Theorems.hex_4b.hex_b8.Thm_GlobalTheory_RunJoin_InhAll_DF_twoW
import Theorems.hex_5a.hex_4b.Thm_GlobalTheory_RunJoin_InhAll_size_eq
import Theorems.hex_50.hex_c8.Thm_Formalism_BasicNotions_ParamsT_nW_even
import Theorems.hex_1b.hex_d9.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_Tq_eq
import Theorems.hex_47.hex_81.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_two_le_DQ
import Theorems.hex_3d.hex_a1.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_sA_lin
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
theorem _root_.solution : (X.T : ℝ) * (wL j X).size ≤ (ka j X).size + X.T := by
  have hDk : (DF (ka j X) : ℝ) = D.R.f * (sA (D.R.sigW j).1 X.kl (X.Tq * X.Q - 2) +
      sA (D.R.sigW j).2 (X.Tq * X.Q0) (X.Tq * X.Q - 2)) :=
    DF_twoW (D := D) (j := j) X.kl (X.Tq * X.Q0) (X.Tq * X.Q - 2) D.R.nV X.nV_even
  have hDL : (DF (wL j X) : ℝ) = D.R.f * (sA (D.R.sigW j).1 X.Q0 X.Q + sA (D.R.sigW j).2 X.Q0 X.Q) :=
    DF_twoW (D := D) (j := j) X.Q0 X.Q0 X.Q X.nW X.nW_even
  have hsK : (ka j X).size = DF (ka j X) + D.R.f * mu D j * D.R.r * D.R.nV + 1 := size_eq _
  have hsL : (wL j X).size = DF (wL j X) + D.R.f * mu D j * D.R.r * X.nW + 1 := size_eq _
  have hT : X.T ≤ X.Tq := by rw [X.Tq_eq]; omega
  have hTQ0 : X.T * X.Q0 ≤ X.Tq * X.Q0 := Nat.mul_le_mul_right _ hT
  have hkl : X.Tq * X.Q0 ≤ X.kl := Nat.le_add_left (X.Tq * X.Q0) ((Dm D + 2) * X.nW + 2 * D.R.r)
  have hsplitQ : X.Tq * X.Q = X.T * X.Q + (Dm D + 2) * X.Q := by rw [X.Tq_eq]; ring
  have hgk : X.T * X.Q ≤ X.Tq * X.Q - 2 :=
    Nat.le_sub_of_add_le (by rw [hsplitQ]; exact Nat.add_le_add_left X.two_le_DQ _)
  have i1 := sA_lin (p := (D.R.sigW j).1) (l1 := X.Q0) (g1 := X.Q) (l2 := X.kl) (g2 := X.Tq * X.Q - 2)
    (a1 := (X.T : ℝ)) (a2 := 1) (e := 0) (fun c _ => by
      rw [one_mul, add_zero]
      have : X.T * (X.Q0 + c * X.Q) ≤ X.kl + c * (X.Tq * X.Q - 2) := by
        calc X.T * (X.Q0 + c * X.Q) = X.T * X.Q0 + c * (X.T * X.Q) := by ring
          _ ≤ X.kl + c * (X.Tq * X.Q - 2) := Nat.add_le_add (hTQ0.trans hkl) (Nat.mul_le_mul_left c hgk)
      exact_mod_cast this)
  have i2 := sA_lin (p := (D.R.sigW j).2) (l1 := X.Q0) (g1 := X.Q) (l2 := X.Tq * X.Q0) (g2 := X.Tq * X.Q - 2)
    (a1 := (X.T : ℝ)) (a2 := 1) (e := 0) (fun c _ => by
      rw [one_mul, add_zero]
      have : X.T * (X.Q0 + c * X.Q) ≤ X.Tq * X.Q0 + c * (X.Tq * X.Q - 2) := by
        calc X.T * (X.Q0 + c * X.Q) = X.T * X.Q0 + c * (X.T * X.Q) := by ring
          _ ≤ X.Tq * X.Q0 + c * (X.Tq * X.Q - 2) := Nat.add_le_add hTQ0 (Nat.mul_le_mul_left c hgk)
      exact_mod_cast this)
  have hf0 : (0 : ℝ) ≤ D.R.f := by positivity
  have j1 := mul_le_mul_of_nonneg_left i1 hf0
  have j2 := mul_le_mul_of_nonneg_left i2 hf0
  have hmu := one_le_mu (D := D) (j := j)
  have hfmr : (0 : ℝ) ≤ D.R.f * mu D j * D.R.r :=
    mul_nonneg (mul_nonneg hf0 (by linarith)) (by positivity)
  have hsplit : (D.R.nV : ℝ) = X.nP + X.T * X.nW := by exact_mod_cast X.split
  have hnP := mul_nonneg hfmr (Nat.cast_nonneg (α := ℝ) X.nP)
  rw [hsK, hsL, hDk, hDL, hsplit]
  linarith
end GlobalTheory.RunJoin.InhAll
