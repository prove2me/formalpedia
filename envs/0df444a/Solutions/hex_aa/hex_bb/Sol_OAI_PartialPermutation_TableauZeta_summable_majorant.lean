-- Prove2me | solution 1 for OAI.PartialPermutation.TableauZeta.summable_majorant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-15T21:27:45.12819+00:00
-- url     : https://prove2.me/submissions/01a67641-4701-4d82-a36d-ca65b3c40d50

-- Generated from openai/math@1581d4c lean/OAI/RepresentationTheory/PartialPermutation/TableauWeights.lean:L35-L50
-- (upload_full_project.md Phase 4): solution for node OAI.PartialPermutation.TableauZeta.summable_majorant. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_f9.hex_4b.Def_PartialPermutation
import Definitions.hex_cd.hex_e2.Def_OAI_RepresentationTheory_PartialPermutation_SchurAverage
import Definitions.hex_91.hex_3a.Def_OAI_RepresentationTheory_PartialPermutation_ModuleTransport
import Definitions.hex_be.hex_43.Def_OAI_RepresentationTheory_PartialPermutation_Components
import Definitions.hex_d8.hex_7d.Def_OAI_RepresentationTheory_PartialPermutation_CentralKernels
import Definitions.hex_23.hex_eb.Def_OAI_RepresentationTheory_PartialPermutation_CompleteKernels
import Definitions.hex_2b.hex_d6.Def_OAI_RepresentationTheory_PartialPermutation_RegularRepresentation
import Definitions.hex_2a.hex_30.Def_OAI_RepresentationTheory_PartialPermutation_Plancherel
import Definitions.hex_1d.hex_d3.Def_OAI_RepresentationTheory_PartialPermutation_TrivialRepresentation
import Definitions.hex_dd.hex_22.Def_OAI_RepresentationTheory_PartialPermutation_ConvolutionKernels
import Definitions.hex_57.hex_91.Def_OAI_RepresentationTheory_PartialPermutation_ComponentGeometry
import Definitions.hex_03.hex_05.Def_OAI_RepresentationTheory_PartialPermutation_SmallKernels
import Definitions.hex_30.hex_f6.Def_OAI_RepresentationTheory_PartialPermutation_ProjectionCovers
import Definitions.hex_e9.hex_32.Def_OAI_RepresentationTheory_PartialPermutation_Restriction
import Definitions.hex_53.hex_a3.Def_OAI_RepresentationTheory_PartialPermutation_IsotypicMatrices
import Definitions.hex_ec.hex_93.Def_OAI_RepresentationTheory_PartialPermutation_IsotypicKernels
import Definitions.hex_93.hex_db.Def_OAI_RepresentationTheory_PartialPermutation_Equivalences
import Definitions.hex_7a.hex_2f.Def_OAI_RepresentationTheory_PartialPermutation_SymmetricTransfer
import Definitions.hex_c9.hex_3b.Def_OAI_RepresentationTheory_PartialPermutation_StandardTableaux
import Definitions.hex_e7.hex_1f.Def_OAI_RepresentationTheory_PartialPermutation_RankFillings
import Definitions.hex_68.hex_1a.Def_OAI_RepresentationTheory_PartialPermutation_DiagonalBounds
import Definitions.hex_40.hex_49.Def_OAI_RepresentationTheory_PartialPermutation_FillingExtensions
import Definitions.hex_a0.hex_c4.Def_OAI_RepresentationTheory_PartialPermutation_Interleavings
import Definitions.hex_2b.hex_6a.Def_OAI_RepresentationTheory_PartialPermutation_RowBounds
import Definitions.hex_e1.hex_ed.Def_OAI_RepresentationTheory_PartialPermutation_Truncation
import Definitions.hex_ea.hex_b0.Def_OAI_RepresentationTheory_PartialPermutation_TailBounds
import Definitions.hex_6a.hex_ab.Def_OAI_RepresentationTheory_PartialPermutation_DiagramCounts
import Definitions.hex_de.hex_67.Def_OAI_RepresentationTheory_PartialPermutation_DeficitCounts
import Definitions.hex_73.hex_f6.Def_OAI_RepresentationTheory_PartialPermutation_TableauWeights
import Theorems.hex_59.hex_73.Thm_OAI_PartialPermutation_DiagramCounting_partitionCount_subexponential

-- ---- from OAI.RepresentationTheory.PartialPermutation.TableauWeights ----
namespace OAI

section
namespace PartialPermutation
namespace TableauZeta
noncomputable section
open Finset Filter
open Tableau DiagramCounting

lemma summable_majorant (u : ℝ) (hu : 0 < u) : Summable (majorant u) := by
  let a := u*Real.log 2/8
  have ha : 0 < a := by dsimp [a]; exact div_pos (mul_pos hu (Real.log_pos (by norm_num))) (by norm_num)
  have hs : Summable (fun k : ℕ => (2*Real.exp (u*Real.log 2))*Real.exp ((k:ℝ)*(-a/2))) :=
    (Real.summable_exp_nat_mul_iff.mpr (by linarith)).mul_left _
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [partitionCount_subexponential (a/2) (by positivity)] with k hk
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ majorant u k by unfold majorant; positivity)]
  calc
    majorant u k ≤ 2*Real.exp ((a/2)*k)*Real.exp (u*Real.log 2-a*k) := by
      unfold majorant
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) (Real.exp_nonneg _)
    _ = (2*Real.exp (u*Real.log 2))*Real.exp ((k:ℝ)*(-a/2)) := by
      rw [mul_assoc,← Real.exp_add,mul_assoc,← Real.exp_add]
      congr 2
      ring

end
end TableauZeta
end PartialPermutation
end

end OAI

-- ---- platform node ----
open OAI OAI.PartialPermutation OAI.PartialPermutation.TableauZeta
open Finset Filter
open Tableau DiagramCounting


theorem solution : type_of% @_root_.OAI.PartialPermutation.TableauZeta.summable_majorant := @_root_.OAI.PartialPermutation.TableauZeta.summable_majorant
