-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Lift2.TrM.continuous_colEl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:20:15.874588+00:00
-- url     : https://prove2.me/submissions/23b727a5-a766-44c8-8809-c1ca034653c4

import Definitions.hex_40.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_AvgData
import Definitions.hex_6a.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SmoothColumnLifts_FinSumFinEquivSymmEq
import Theorems.hex_a5.hex_79.Thm_PositivityTheory_RgUd_Form_U_Lift2_TrM_continuous_unip
import Theorems.hex_f9.hex_55.Thm_PositivityTheory_RgUd_Form_U_Lift2_TrM_continuous_blkAt
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir PositivityTheory.RgUd.Form
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Lift2 PositivityTheory.RgUd.Form.U.Lift2.TrM
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Form.U.Lift2.TrM
theorem _root_.solution (m N : ℕ) (h : m + 2 ≤ N) : Continuous (colEl k m N h) :=
  (continuous_blkAt (m + 2) N h).comp (continuous_unip (m + 1))
end PositivityTheory.RgUd.Form.U.Lift2.TrM
