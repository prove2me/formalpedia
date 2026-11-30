-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FrameWedge.fibMat_row_castAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:32:32.562831+00:00
-- url     : https://prove2.me/submissions/f3b585ac-58b5-444f-8e85-b18f1f427450

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapWedgeCompat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FrameWedge
namespace GlobalTheory.TorsionForm.FrameWedge
theorem _root_.solution (n : ℕ) {g : ℕ} (a : Matrix (Fin g) (Fin g) ℂ) (k : Fin (n + n)) :
    fibMat n a (Fin.castAdd g k) = Pi.single (Fin.castAdd g k) 1 := by
  funext j
  refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
  · simp [fibMat, Pi.single_apply, Matrix.one_apply, eq_comm]
  · have h : Fin.natAdd (n + n) j' ≠ Fin.castAdd g k := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [fibMat, Pi.single_apply, h]
end GlobalTheory.TorsionForm.FrameWedge
