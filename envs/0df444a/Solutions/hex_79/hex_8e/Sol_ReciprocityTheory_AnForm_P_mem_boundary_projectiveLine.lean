-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.mem_boundary_projectiveLine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:54:00.557213+00:00
-- url     : https://prove2.me/submissions/66cdad0b-795f-4a61-984e-042272bf6969

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
import Theorems.hex_a0.hex_ea.Thm_ReciprocityTheory_AnForm_P_fsGk_zero
import Theorems.hex_d9.hex_a7.Thm_ReciprocityTheory_AnForm_P_fsGk_one
import Theorems.hex_c6.hex_e9.Thm_ReciprocityTheory_AnForm_P_projectiveLine_section_self_infty
import Theorems.hex_a2.hex_2f.Thm_ReciprocityTheory_AnForm_P_projectiveLine_section_self_coe
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


attribute [local simp] ReciprocityTheory.AnForm.P.fsGk_zero
attribute [local simp] ReciprocityTheory.AnForm.P.fsGk_one

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution (y : OnePoint ℂ) : y ∈ bdry projectiveLinePairSection ↔ y = (OnePoint.infty : OnePoint ℂ) := by
  induction y using OnePoint.rec with
  | infty => simp [bdry, projectiveLine_section_self_infty]
  | coe z => simp [bdry, projectiveLine_section_self_coe]
end ReciprocityTheory.AnForm.P
