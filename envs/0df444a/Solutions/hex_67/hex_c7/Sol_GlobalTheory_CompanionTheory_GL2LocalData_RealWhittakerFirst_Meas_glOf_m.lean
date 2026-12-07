-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Meas.glOf_m
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:29:49.781116+00:00
-- url     : https://prove2.me/submissions/d2d29c04-bb56-412f-9d58-ac0543ed381a

import Mathlib
import Definitions.hex_1e.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Sec2
import Definitions.hex_2a.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableRealIntegrands
import Theorems.hex_13.hex_78.Thm_GlobalTheory_CompanionTheory_GL2LocalData_RealWhittakerFirst_Meas_det_m
import Theorems.hex_58.hex_22.Thm_GlobalTheory_CompanionTheory_GL2LocalData_RealWhittakerFirst_Meas_glOf_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Complex Ad3 Ad3.LR Ad3.K.GL2LocalData Ad3.K.GL2LocalData.WR GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2LocalData GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Meas
variable {α : Type*} [MeasurableSpace α]
namespace GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Meas
theorem _root_.solution {A : α → Mt} (hA : MM A) : MM fun a => (glOf (A a)).val := by
  intro i j
  have hs : MeasurableSet {a | (A a).det ≠ 0} :=
    (measurableSet_singleton (0 : ℝ)).compl.preimage (det_m hA)
  have : (fun a => (glOf (A a)).val i j) =
      fun a => if (A a).det ≠ 0 then A a i j else (1 : Mt) i j := by
    funext a
    rw [glOf_val]
    split_ifs <;> rfl
  rw [this]
  exact Measurable.ite hs (hA i j) measurable_const
end GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Meas
