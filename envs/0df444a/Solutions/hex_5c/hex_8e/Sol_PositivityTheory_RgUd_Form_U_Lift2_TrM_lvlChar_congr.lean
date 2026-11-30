-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Lift2.TrM.lvlChar_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:02:29.883598+00:00
-- url     : https://prove2.me/submissions/c4d797ec-c505-43e4-ac61-c01d0bbb56c9

import Definitions.hex_40.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_AvgData
import Definitions.hex_6a.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SmoothColumnLifts_FinSumFinEquivSymmEq
import Theorems.hex_e1.hex_c6.Thm_PositivityTheory_RgUd_Form_U_Lift2_TrM_lvlChar_apply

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
theorem _root_.solution (ψ : AddChar k Circle) (N n : ℕ) (u u' : derUnip k N n)
    (h : ∀ r c : Fin N, n - 1 ≤ (r : ℕ) →
      ((u : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) r c = ((u' : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) r c) :
    lvlChar k ψ N n u = lvlChar k ψ N n u' := by
  rw [lvlChar_apply, lvlChar_apply]
  congr 2
  exact Finset.sum_congr rfl fun p hp => h _ _ (Finset.mem_filter.1 hp).2.2
end PositivityTheory.RgUd.Form.U.Lift2.TrM
