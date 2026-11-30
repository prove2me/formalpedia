-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Lift2.TrM.twKer_le_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:20:20.056885+00:00
-- url     : https://prove2.me/submissions/dc88e011-1aa0-4ee1-a8d4-195d7146c155

import Definitions.hex_40.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_AvgData
import Definitions.hex_6a.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SmoothColumnLifts_FinSumFinEquivSymmEq
import Theorems.hex_db.hex_7b.Thm_PositivityTheory_RgUd_Form_U_Lift2_TrM_lvlChar_succ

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
theorem _root_.solution (ψ : AddChar k Circle) {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V) (m : ℕ) :
    twKer π (derUnip k N (m + 2)) (lvlChar k ψ N (m + 2)) ≤ twKer π (derUnip k N (m + 1)) (lvlChar k ψ N (m + 1)) := by
  refine Submodule.span_le.2 ?_
  rintro w ⟨⟨u, hu⟩, v, rfl⟩
  refine Submodule.subset_span ⟨⟨u, derUnip_succ_le N (m + 1) hu⟩, v, ?_⟩
  rw [lvlChar_succ ψ m N u hu]
end PositivityTheory.RgUd.Form.U.Lift2.TrM
