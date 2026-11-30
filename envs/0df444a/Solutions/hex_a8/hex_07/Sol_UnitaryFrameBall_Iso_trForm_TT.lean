-- Prove2me | solution 1 for UnitaryFrameBall.Iso.trForm_TT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:47:15.137818+00:00
-- url     : https://prove2.me/submissions/adb7a81b-3697-42ca-b504-12e340c9c02a

import Definitions.hex_6c.hex_80.Def_Development_WeilBound_CoreStatements_ArcCellEmbeddings_Imports
import Definitions.hex_2f.hex_72.Def_Development_WeilBound_CoreStatements_ArcCellEmbeddings_TraceVolumeDimensionStandard
import Theorems.hex_6a.hex_0c.Thm_UnitaryFrameBall_Iso_ww_mul
import Theorems.hex_50.hex_34.Thm_UnitaryFrameBall_Iso_TT_apply
import Theorems.hex_6c.hex_b2.Thm_UnitaryFrameBall_Iso_theta_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Matrix Metric Set GlobalTheory.SUVol GlobalTheory.CompanionTheory.Ar.abelian₂
open scoped ENNReal NNReal Pointwise
noncomputable section
open UnitaryFrameBall UnitaryFrameBall.Iso
variable {ι : Type} {r : ℕ}
variable {e : ι → Fin r → ℂ}
namespace UnitaryFrameBall.Iso
theorem _root_.solution [Fintype ι] (he : ∀ i a, e i a = 1 ∨ e i a = -1) (X Y : suLie (fun i => Matrix.diagonal (e i))) :
    trForm (TT he X).1 (TT he Y).1 = trForm X.1 (theta he Y).1 := by
  unfold trForm
  refine Finset.sum_congr rfl fun i _ => congrArg Complex.re ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [TT_apply, TT_apply, theta_apply, ← ww_mul (he i a) (he i c)]
  ring
end UnitaryFrameBall.Iso
