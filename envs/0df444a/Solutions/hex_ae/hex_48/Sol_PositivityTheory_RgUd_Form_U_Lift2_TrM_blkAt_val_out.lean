-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Lift2.TrM.blkAt_val_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:11:34.197133+00:00
-- url     : https://prove2.me/submissions/2b8bc1af-3b58-4322-a883-e405d4ab5597

import Definitions.hex_40.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_AvgData
import Definitions.hex_6a.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SmoothColumnLifts_FinSumFinEquivSymmEq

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
theorem _root_.solution (n N : ℕ) (h : n ≤ N) (g : GL (Fin n) k) (r l : Fin N) (hrl : n ≤ (r : ℕ) ∨ n ≤ (l : ℕ)) :
    ((blkAt k n N h g : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) r l = if r = l then 1 else 0 := by
  rw [blkAt_val]
  by_cases hr : (r : ℕ) < n
  · have hl : ¬ (l : ℕ) < n := by omega
    rw [dif_pos hr, dif_neg hl, if_neg (by rw [Fin.ext_iff]; omega)]
  · rw [dif_neg hr]
end PositivityTheory.RgUd.Form.U.Lift2.TrM
