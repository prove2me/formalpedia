-- Prove2me | solution 1 for OAI.DiscreteFree.labelBump_sub
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-15T10:44:38.634552+00:00
-- url     : https://prove2.me/submissions/adc87d72-9cfd-4c56-ac37-503370606269

-- Generated from openai/math@1581d4c lean/OAI/Analysis/LipschitzFree/LabelBumps.lean:L35-L49
-- (upload_full_project.md Phase 4): solution for node OAI.DiscreteFree.labelBump_sub. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_3f.hex_71.Def_DiscreteLipschitzFree
import Definitions.hex_22.hex_69.Def_OAI_Analysis_LipschitzFree_PortGraphs
import Definitions.hex_fd.hex_95.Def_OAI_Analysis_LipschitzFree_RenormingModel
import Definitions.hex_c9.hex_7a.Def_OAI_Analysis_LipschitzFree_Model
import Definitions.hex_d0.hex_c3.Def_OAI_Analysis_LipschitzFree_Parameters
import Definitions.hex_98.hex_70.Def_OAI_Analysis_LipschitzFree_BoxLabels
import Definitions.hex_ce.hex_58.Def_OAI_Analysis_LipschitzFree_MetricClosure
import Definitions.hex_33.hex_36.Def_OAI_Analysis_LipschitzFree_MetricBlock
import Definitions.hex_4f.hex_27.Def_OAI_Analysis_LipschitzFree_Attachment
import Definitions.hex_18.hex_5b.Def_OAI_Analysis_LipschitzFree_Words
import Definitions.hex_5f.hex_ce.Def_OAI_Analysis_LipschitzFree_StatePaths
import Definitions.hex_16.hex_d9.Def_OAI_Analysis_LipschitzFree_SignedTests
import Definitions.hex_02.hex_95.Def_OAI_Analysis_LipschitzFree_GraphWalks
import Definitions.hex_0d.hex_6a.Def_OAI_Analysis_LipschitzFree_Evaluation
import Definitions.hex_d4.hex_76.Def_OAI_Analysis_LipschitzFree_Coordinates
import Definitions.hex_78.hex_ae.Def_OAI_Analysis_LipschitzFree_AffineWeights
import Definitions.hex_2b.hex_ac.Def_OAI_Analysis_LipschitzFree_LabelBumps

-- ---- from OAI.Analysis.LipschitzFree.LabelBumps ----
namespace OAI

/-!
# Lipschitz label bumps and affine mass estimates
-/

noncomputable section
open scoped BigOperators ENNReal

noncomputable section
namespace DiscreteFree
open scoped BigOperators Classical
variable {M N : Type*} [MetricSpace M] [MetricSpace N]

theorem labelBump_sub (h : M → N) (hh : LipschitzWith 1 h) (a : N)
    {L K : ℝ} (hL : 0 ≤ L) (hK : 0 < K) (x y : M) :
    |labelBump h a L K x - labelBump h a L K y| ≤ (L/K) * dist x y := by
  unfold labelBump
  rw [← mul_sub, abs_mul, abs_of_nonneg hL]
  have hh' : dist (h x) (h y) ≤ dist x y := by simpa using hh.dist_le_mul x y
  calc
    _ ≤ L * |(1-dist a (h x)/K) - (1-dist a (h y)/K)| :=
      mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs _ _ 0) hL
    _ = (L/K) * |dist a (h x) - dist a (h y)| := by
      rw [show (1-dist a (h x)/K) - (1-dist a (h y)/K) =
        -(dist a (h x)-dist a (h y))/K by ring, abs_div, abs_neg, abs_of_pos hK]
      ring
    _ ≤ (L/K) * dist x y := mul_le_mul_of_nonneg_left
      ((show |dist a (h x) - dist a (h y)| ≤ dist (h x) (h y) by simpa only [dist_comm] using abs_dist_sub_le (h x) (h y) a).trans hh') (div_nonneg hL hK.le)

end DiscreteFree
end

end

end OAI

-- ---- platform node ----
open OAI OAI.DiscreteFree
open scoped BigOperators ENNReal
open scoped BigOperators Classical


theorem solution : type_of% @_root_.OAI.DiscreteFree.labelBump_sub := @_root_.OAI.DiscreteFree.labelBump_sub
