-- Prove2me | solution 1 for GlobalTheory.HSChoice.Check.mh2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:50:59.017388+00:00
-- url     : https://prove2.me/submissions/334703db-9ba8-4fae-a08f-6613d0581ff2

import Mathlib
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Theorems.hex_75.hex_db.Thm_GlobalTheory_ChowHt_IsChowFormCycle_homog
import Theorems.hex_b8.hex_85.Thm_GlobalTheory_ChowHt_Model_isChowForm_line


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
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory.ChowHt GlobalTheory.Adelic
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.HSChoice
open GlobalTheory.HSChoice.Check
namespace GlobalTheory.HSChoice.Check
theorem _root_.solution : IsMultiHomogeneous (fun _ => 1) (det2 ℚ) := by
  have := (GlobalTheory.ChowHt.Model.isChowForm_line ℚ).homog
  rwa [Matrix.det_fin_two] at this
end GlobalTheory.HSChoice.Check
