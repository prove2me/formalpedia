-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FibreSq.fderiv_vert_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:33:05.098627+00:00
-- url     : https://prove2.me/submissions/fc2596c1-1171-42b9-a631-30231f22db43

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOn
import Definitions.hex_0e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmul
import Definitions.hex_03.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionFibreGauge
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FibreSq
open GlobalTheory.TorsionForm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.FibreSq
theorem _root_.solution {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : Pt E g → W}
    {b : E} {x : W} (hf : ∀ y, f (b, y) = x) {z : Fin g → ℂ} (hd : DifferentiableAt ℝ f (b, z))
    {w : Pt E g} (hw : w.1 = 0) : fderiv ℝ f (b, z) w = 0 := by
  have h1 : HasFDerivAt (fun y => f (b, y))
      ((fderiv ℝ f (b, z)).comp (ContinuousLinearMap.inr ℝ E (Fin g → ℂ))) z :=
    hd.hasFDerivAt.comp z (hasFDerivAt_prodMk_right b z)
  have h2 : HasFDerivAt (fun y => f (b, y)) (0 : (Fin g → ℂ) →L[ℝ] W) z := by
    simp only [hf]; exact hasFDerivAt_const x z
  have h3 := congrArg (fun L => L w.2) (h1.unique h2)
  have e : w = (0, w.2) := Prod.ext hw rfl
  rw [e]
  simpa using h3
end GlobalTheory.TorsionForm.FibreSq
