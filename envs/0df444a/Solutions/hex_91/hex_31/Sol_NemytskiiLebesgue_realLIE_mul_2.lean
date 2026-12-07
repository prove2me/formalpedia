-- Prove2me | solution 2 for NemytskiiLebesgue.realLIE_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:31:36.680793+00:00
-- url     : https://prove2.me/submissions/0be4ae9a-7913-457c-a74e-f114fcab97d9

module
public import Definitions.hex_c1.hex_4a.Def_LeanPool_NemytskiiLebesgue_Basic
public import Definitions.hex_80.hex_ed.Def_LeanPool_NemytskiiLebesgue_RealIso
set_option autoImplicit true
@[expose] public section
public section
open NemytskiiLebesgue
open scoped NemytskiiLebesgue
open MeasureTheory
open scoped ENNReal
theorem solution (c s : ℝ) : realLIE (c * s) = c • realLIE s := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
