-- Prove2me | solution 1 for GlobalTheory.RunJoin.InhAll.wF_size_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:44:30.997937+00:00
-- url     : https://prove2.me/submissions/240ed61a-3964-4c1e-90ba-d00c29a904a8

import Mathlib
import Definitions.hex_2d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PageOKRun
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
import Definitions.hex_25.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_N0LeNs
import Theorems.hex_16.hex_74.Thm_GlobalTheory_RunJoin_InhAll_one_le_mu
import Theorems.hex_4b.hex_b8.Thm_GlobalTheory_RunJoin_InhAll_DF_twoW
import Theorems.hex_5a.hex_4b.Thm_GlobalTheory_RunJoin_InhAll_size_eq
import Theorems.hex_80.hex_9d.Thm_GlobalTheory_RunJoin_InhAll_sig_add
import Theorems.hex_50.hex_c8.Thm_Formalism_BasicNotions_ParamsT_nW_even
import Theorems.hex_47.hex_81.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_two_le_DQ
import Theorems.hex_db.hex_9d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_r_pos
import Theorems.hex_3d.hex_a1.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_sA_lin
import Theorems.hex_42.hex_5c.Thm_P2M_Formalism_BasicNotions_ParamsT_even_nP__d16dd7786498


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
theorem _root_.solution (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) : (wF j X).size ≤ ((Dm D : ℝ) + 2) * (wL j X).size +
    2 * (D.R.f : ℝ) * (D.R.r : ℝ) ^ 2 + (D.R.f : ℝ) * (D.R.r : ℝ) ^ 2 * X.nP + 1 := by
  have hDF : (DF (wF j X) : ℝ) = D.R.f * (sA (D.R.sigW j).1 ((Dm D + 2) * X.nW + 2 * D.R.r + (Dm D + 2) * X.Q0)
      ((Dm D + 2) * X.Q - 2) + sA (D.R.sigW j).2 ((Dm D + 2) * X.Q0) ((Dm D + 2) * X.Q - 2)) :=
    DF_twoW (D := D) (j := j) ((Dm D + 2) * X.nW + 2 * D.R.r + (Dm D + 2) * X.Q0) ((Dm D + 2) * X.Q0)
      ((Dm D + 2) * X.Q - 2) X.nP X.even_nP₂
  have hDL : (DF (wL j X) : ℝ) = D.R.f * (sA (D.R.sigW j).1 X.Q0 X.Q + sA (D.R.sigW j).2 X.Q0 X.Q) :=
    DF_twoW (D := D) (j := j) X.Q0 X.Q0 X.Q X.nW X.nW_even
  have hsF : (wF j X).size = DF (wF j X) + D.R.f * mu D j * D.R.r * X.nP + 1 := size_eq _
  have hsL : (wL j X).size = DF (wL j X) + D.R.f * mu D j * D.R.r * X.nW + 1 := size_eq _
  have hDQ : ((((Dm D + 2) * X.Q - 2 : ℕ)) : ℝ) = ((Dm D : ℝ) + 2) * X.Q - 2 := by
    rw [Nat.cast_sub X.two_le_DQ]; push_cast; ring
  have i1 := sA_lin (p := (D.R.sigW j).1) (l1 := (Dm D + 2) * X.nW + 2 * D.R.r + (Dm D + 2) * X.Q0)
    (g1 := (Dm D + 2) * X.Q - 2) (l2 := X.Q0) (g2 := X.Q)
    (a1 := 1) (a2 := ((Dm D : ℝ) + 2)) (e := ((Dm D : ℝ) + 2) * X.nW + 2 * D.R.r) (fun c _ => by
      rw [one_mul]
      have : (Dm D + 2) * X.nW + 2 * D.R.r + (Dm D + 2) * X.Q0 + c * ((Dm D + 2) * X.Q - 2) ≤
          (Dm D + 2) * (X.Q0 + c * X.Q) + ((Dm D + 2) * X.nW + 2 * D.R.r) := by
        calc (Dm D + 2) * X.nW + 2 * D.R.r + (Dm D + 2) * X.Q0 + c * ((Dm D + 2) * X.Q - 2)
            ≤ (Dm D + 2) * X.nW + 2 * D.R.r + (Dm D + 2) * X.Q0 + c * ((Dm D + 2) * X.Q) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left c (Nat.sub_le _ _)) _
          _ = (Dm D + 2) * (X.Q0 + c * X.Q) + ((Dm D + 2) * X.nW + 2 * D.R.r) := by ring
      exact_mod_cast this)
  have i2 := sA_lin (p := (D.R.sigW j).2) (l1 := (Dm D + 2) * X.Q0)
    (g1 := (Dm D + 2) * X.Q - 2) (l2 := X.Q0) (g2 := X.Q)
    (a1 := 1) (a2 := ((Dm D : ℝ) + 2)) (e := 0) (fun c _ => by
      rw [one_mul, add_zero]
      have : (Dm D + 2) * X.Q0 + c * ((Dm D + 2) * X.Q - 2) ≤ (Dm D + 2) * (X.Q0 + c * X.Q) := by
        calc (Dm D + 2) * X.Q0 + c * ((Dm D + 2) * X.Q - 2)
            ≤ (Dm D + 2) * X.Q0 + c * ((Dm D + 2) * X.Q) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left c (Nat.sub_le _ _)) _
          _ = (Dm D + 2) * (X.Q0 + c * X.Q) := by ring
      exact_mod_cast this)
  have hf0 : (0 : ℝ) ≤ D.R.f := by positivity
  have hr0 : (0 : ℝ) ≤ D.R.r := by positivity
  have hD0 : (0 : ℝ) ≤ Dm D := by positivity
  have hW0 : (0 : ℝ) ≤ X.nW := by positivity
  have hP0 : (0 : ℝ) ≤ X.nP := by positivity
  have j1 := mul_le_mul_of_nonneg_left i1 hf0
  have j2 := mul_le_mul_of_nonneg_left i2 hf0
  have hmu := one_le_mu (D := D) (j := j)
  have hpr : (((D.R.sigW j).1 : ℕ) : ℝ) ≤ D.R.r := by
    have := sig_add (D := D) h1 h2
    exact_mod_cast (show (D.R.sigW j).1 ≤ D.R.r by omega)
  have hnPW : (X.nP : ℝ) ≤ X.nW := by exact_mod_cast X.nP_le_nW
  have a1 : 0 ≤ (D.R.f : ℝ) * (((Dm D : ℝ) + 2) * X.nW) * (D.R.r - (D.R.sigW j).1) :=
    mul_nonneg (mul_nonneg hf0 (by positivity)) (by linarith)
  have a2 : 0 ≤ (D.R.f : ℝ) * D.R.r * (D.R.r - (D.R.sigW j).1) :=
    mul_nonneg (mul_nonneg hf0 hr0) (by linarith)
  have a3 : 0 ≤ (D.R.f : ℝ) * D.R.r * (mu D j - 1) * (((Dm D : ℝ) + 2) * X.nW - X.nP) :=
    mul_nonneg (mul_nonneg (mul_nonneg hf0 hr0) (by linarith)) (by nlinarith)
  have hr1 : (1 : ℝ) ≤ D.R.r := by exact_mod_cast r_pos D
  have a4 : 0 ≤ (D.R.f : ℝ) * X.nP * (D.R.r * (D.R.r - 1)) :=
    mul_nonneg (mul_nonneg hf0 hP0) (mul_nonneg hr0 (by linarith))
  rw [hsF, hsL, hDF, hDL]
  linarith
end GlobalTheory.RunJoin.InhAll
